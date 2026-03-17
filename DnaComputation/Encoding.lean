import Mathlib
import DnaComputation.Graph
import DnaComputation.DNA

namespace DnaComputation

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
  (w.map encodeVertex).flatten

def encodesPath {V : Type} [VertexEncoding V] (w : List V) (s : Strand) : Prop :=
  s = encodePath w

def encodeEdge {V : Type} [VertexEncoding V] (u v : V) : Strand :=
  vertexSuffix u ++ vertexPrefix v

def overlap (s₁ s₂ : Strand) : Prop :=
  ∃ t : Strand, t.length = halfLen ∧
    t = s₁.drop (s₁.length - halfLen) ∧
    t = s₂.take halfLen

end DnaComputation
