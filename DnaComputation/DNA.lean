import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

namespace DnaComputation

inductive Base
| A | T | C | G
deriving DecidableEq, Repr

abbrev Strand := List Base

structure Graph (V : Type) where
  edges : V → V → Prop

def validPath {V : Type} (G : Graph V) (w : List V) : Prop :=
  w ≠ [] ∧ List.IsChain G.edges w

def isHamiltonian {V : Type} [Fintype V] (G : Graph V) (w : List V) : Prop :=
  validPath G w ∧ w.Nodup ∧ w.length = Fintype.card V

def halfLen : ℕ := 10

def vertexLen : ℕ := 2 * halfLen

class VertexEncoding (V : Type) where
  encodeVertex : V → Strand
  injective : Function.Injective encodeVertex
  length_vertex : ∀ v, (encodeVertex v).length = vertexLen

def encodeVertex {V : Type} [VertexEncoding V] (v : V) : Strand :=
  VertexEncoding.encodeVertex v

def vertexPrefix {V : Type} [VertexEncoding V] (v : V) : Strand :=
  (encodeVertex v).take halfLen

def vertexSuffix {V : Type} [VertexEncoding V] (v : V) : Strand :=
  (encodeVertex v).drop halfLen

def encodePath {V : Type} [VertexEncoding V] (w : List V) : Strand :=
  match w with
  | [] => []
  | v :: t => encodeVertex v ++ (t.map vertexSuffix).flatten

def encodesPath {V : Type} [VertexEncoding V] (w : List V) (s : Strand) : Prop :=
  s = encodePath w

lemma vertexSuffix_length {V : Type} [VertexEncoding V] (v : V) :
    (vertexSuffix v).length = halfLen := by
  have hVertexLen : (encodeVertex v).length = vertexLen := by
    simpa [encodeVertex] using (VertexEncoding.length_vertex v)
  simp [vertexSuffix, hVertexLen, vertexLen, halfLen]

lemma suffixFlatten_length {V : Type} [VertexEncoding V] (w : List V) :
    ((w.map vertexSuffix).flatten).length = halfLen * w.length := by
  induction w with
  | nil =>
      simp
  | cons v t ih =>
      simp [vertexSuffix_length, ih, Nat.mul_add, Nat.add_comm]

lemma encodePath_length_of_cons {V : Type} [VertexEncoding V] (v : V) (t : List V) :
    (encodePath (v :: t)).length = vertexLen + halfLen * t.length := by
  have hVertexLen : (encodeVertex v).length = vertexLen := by
    simpa [encodeVertex] using (VertexEncoding.length_vertex v)
  have hs : (List.map (List.length ∘ vertexSuffix) t).sum = halfLen * t.length := by
    induction t with
    | nil =>
        simp
    | cons x xs ih =>
        simp [vertexSuffix_length, ih, Nat.mul_add, Nat.add_comm]
  calc
    (encodePath (v :: t)).length
        = (encodeVertex v).length + (List.map List.length (t.map vertexSuffix)).sum := by
            simp [encodePath, List.length_flatten]
    _ = (encodeVertex v).length + halfLen * t.length := by
          simpa using congrArg (fun n => (encodeVertex v).length + n) hs
    _ = vertexLen + halfLen * t.length := by simp [hVertexLen]

lemma encodePath_length_of_ne {V : Type} [VertexEncoding V] {w : List V} (hNe : w ≠ []) :
    (encodePath w).length = vertexLen + halfLen * (w.length - 1) := by
  cases w with
  | nil =>
      contradiction
  | cons v t =>
      simp [encodePath_length_of_cons]

def encodeEdge {V : Type} [VertexEncoding V] (u v : V) : Strand :=
  vertexSuffix u ++ vertexPrefix v

end DnaComputation
