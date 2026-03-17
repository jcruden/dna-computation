import Mathlib

namespace DnaComputation

structure Graph (V : Type) where
  edges : V → V → Prop

def validPath {V : Type} (G : Graph V) (w : List V) : Prop :=
  w ≠ [] ∧ List.IsChain G.edges w

def isHamiltonian {V : Type} [Fintype V] (G : Graph V) (w : List V) : Prop :=
  validPath G w ∧ w.Nodup ∧ w.length = Fintype.card V

end DnaComputation
