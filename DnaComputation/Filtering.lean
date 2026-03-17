import Mathlib
import DnaComputation.DNA
import DnaComputation.Graph
import DnaComputation.Encoding

namespace DnaComputation

def desiredStrandLength {V : Type} [Fintype V] [VertexEncoding V] : ℕ :=
  vertexLen * Fintype.card V

def hasDesiredLength {V : Type} [Fintype V] [VertexEncoding V] (s : Strand) : Prop :=
  s.length = desiredStrandLength (V := V)

def containsAllVertices {V : Type} [Fintype V] [VertexEncoding V] (s : Strand) : Prop :=
  ∃ w : List V, encodesPath w s ∧ ∀ v : V, v ∈ w

def correctEndpoints {V : Type} [Fintype V] [VertexEncoding V]
    (start finish : V) (s : Strand) : Prop :=
  ∃ w : List V, encodesPath w s ∧
    w.head? = some start ∧ w.getLast? = some finish

def validSolution {V : Type} [Fintype V] [VertexEncoding V] (G : Graph V) (s : Strand) : Prop :=
  ∃ w : List V, encodesPath w s ∧ isHamiltonian G w

end DnaComputation
