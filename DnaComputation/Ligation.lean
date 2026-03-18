import DnaComputation.DNA
import Mathlib.Data.List.Chain

namespace DnaComputation

def ligationStep (s₁ s₂ s₃ : Strand) : Prop :=
  s₁.length ≥ halfLen ∧ s₂.length ≥ halfLen ∧
    s₁.drop (s₁.length - halfLen) = s₂.take halfLen ∧
    s₃ = s₁ ++ s₂.drop halfLen

class EdgeOverlapEncoding {V : Type} [VertexEncoding V] (G : Graph V) : Prop where
  edge_iff_overlap : ∀ u v : V, G.edges u v ↔ vertexSuffix u = vertexPrefix v

lemma halfLen_le_vertexLen : halfLen ≤ vertexLen := by
  simp [vertexLen, halfLen]

inductive rawTubeReachable {V : Type} [VertexEncoding V] (G : Graph V) : Strand → Prop
  | vertex (v : V) : rawTubeReachable G (encodeVertex v)
  | edge (u v : V) (hEdge : G.edges u v) : rawTubeReachable G (encodeEdge u v)
  | ligate {s₁ s₂ s₃ : Strand} :
      rawTubeReachable G s₁ →
      rawTubeReachable G s₂ →
      ligationStep s₁ s₂ s₃ →
      rawTubeReachable G s₃

inductive rawPathReachable {V : Type} (G : Graph V) : List V → Prop
  | singleton (v : V) : rawPathReachable G [v]
  | cons {u v : V} {w : List V} :
      G.edges u v →
      rawPathReachable G (v :: w) →
      rawPathReachable G (u :: v :: w)

lemma validPath_of_rawPathReachable {V : Type} (G : Graph V) :
    ∀ {w : List V}, rawPathReachable G w → validPath G w := by
  intro w hRaw
  induction hRaw with
  | singleton v =>
      exact ⟨by simp, by simp⟩
  | @cons u v w hEdge hTail ih =>
      rcases ih with ⟨hNeTail, hChainTail⟩
      have hChain : List.IsChain G.edges (u :: v :: w) := by
        apply List.IsChain.cons hChainTail
        intro y hy
        cases hy
        simpa using hEdge
      exact ⟨by simp, hChain⟩

lemma rawPathReachable_of_validPath {V : Type} (G : Graph V) :
    ∀ {w : List V}, validPath G w → rawPathReachable G w := by
  intro w hPath
  induction w with
  | nil =>
      exact False.elim (hPath.1 rfl)
  | cons u t ih =>
      cases t with
      | nil =>
          exact rawPathReachable.singleton u
      | cons v w =>
          have hDecomp : (∀ y ∈ (v :: w).head?, G.edges u y) ∧ List.IsChain G.edges (v :: w) := by
            exact (List.isChain_cons).1 hPath.2
          have hEdge : G.edges u v := by
            exact hDecomp.1 v (by simp)
          have hTailPath : validPath G (v :: w) := ⟨by simp, hDecomp.2⟩
          exact rawPathReachable.cons hEdge (ih hTailPath)

lemma encodePath_singleton {V : Type} [VertexEncoding V] (v : V) :
    encodePath [v] = encodeVertex v := by
  simp [encodePath]

lemma take_halfLen_encodePath_cons {V : Type} [VertexEncoding V]
    (v : V) (w : List V) :
    (encodePath (v :: w)).take halfLen = vertexPrefix v := by
  have hLen : halfLen ≤ (encodeVertex v).length := by
    calc
      halfLen ≤ vertexLen := halfLen_le_vertexLen
      _ = (encodeVertex v).length := by
        symm
        simpa [encodeVertex] using (VertexEncoding.length_vertex v)
  simp [encodePath, vertexPrefix, List.take_append_of_le_length, hLen]

lemma drop_halfLen_encodePath_cons {V : Type} [VertexEncoding V]
    (v : V) (w : List V) :
    (encodePath (v :: w)).drop halfLen =
      vertexSuffix v ++ (w.map vertexSuffix).flatten := by
  have hLen : halfLen ≤ (encodeVertex v).length := by
    calc
      halfLen ≤ vertexLen := halfLen_le_vertexLen
      _ = (encodeVertex v).length := by
        symm
        simpa [encodeVertex] using (VertexEncoding.length_vertex v)
  simp [encodePath, vertexSuffix, List.drop_append_of_le_length, hLen]

lemma ligationStep_of_edge
    {V : Type} [VertexEncoding V] {G : Graph V} [EdgeOverlapEncoding G]
    {u v : V} {w : List V} (hEdge : G.edges u v) :
    ligationStep (encodeVertex u) (encodePath (v :: w))
      (encodePath (u :: v :: w)) := by
  constructor
  · have hLen : (encodeVertex u).length = vertexLen := by
      simpa [encodeVertex] using (VertexEncoding.length_vertex u)
    calc
      halfLen ≤ vertexLen := halfLen_le_vertexLen
      _ = (encodeVertex u).length := by simp [hLen]
  constructor
  · have hLenV : halfLen ≤ (encodeVertex v).length := by
      calc
        halfLen ≤ vertexLen := halfLen_le_vertexLen
        _ = (encodeVertex v).length := by
          symm
          simpa [encodeVertex] using (VertexEncoding.length_vertex v)
    have hLenApp : (encodeVertex v).length ≤ (encodePath (v :: w)).length := by
      simp [encodePath]
    exact le_trans hLenV hLenApp
  constructor
  · have hLenU : (encodeVertex u).length = vertexLen := by
      simpa [encodeVertex] using (VertexEncoding.length_vertex u)
    have hDropU : (encodeVertex u).drop ((encodeVertex u).length - halfLen) = vertexSuffix u := by
      have : (encodeVertex u).length - halfLen = halfLen := by
        simp [hLenU, vertexLen, halfLen]
      simp [vertexSuffix, this]
    have hTakeV : (encodePath (v :: w)).take halfLen = vertexPrefix v :=
      take_halfLen_encodePath_cons v w
    have hov : vertexSuffix u = vertexPrefix v :=
      (EdgeOverlapEncoding.edge_iff_overlap u v).1 hEdge
    simpa [hDropU, hTakeV] using hov
  · calc
      encodePath (u :: v :: w)
          = encodeVertex u ++ (vertexSuffix v ++ (w.map vertexSuffix).flatten) := by
              simp [encodePath]
      _ = encodeVertex u ++ (encodePath (v :: w)).drop halfLen := by
            simp [drop_halfLen_encodePath_cons]

lemma rawTubeReachable_of_rawPathReachable
    {V : Type} [VertexEncoding V] {G : Graph V} [EdgeOverlapEncoding G] :
    ∀ {w : List V}, rawPathReachable G w → rawTubeReachable G (encodePath w) := by
  intro w hRaw
  induction hRaw with
  | singleton v =>
      simpa [encodePath_singleton] using (rawTubeReachable.vertex (G := G) v)
  | @cons u v w hEdge hTail ih =>
      exact rawTubeReachable.ligate
        (rawTubeReachable.vertex (G := G) u)
        ih
        (ligationStep_of_edge (G := G) (w := w) hEdge)

lemma rawTubeReachable_of_validPath
    {V : Type} [VertexEncoding V] {G : Graph V} [EdgeOverlapEncoding G]
    {w : List V} :
    validPath G w → rawTubeReachable G (encodePath w) := by
  intro hPath
  exact rawTubeReachable_of_rawPathReachable (rawPathReachable_of_validPath G hPath)

end DnaComputation
