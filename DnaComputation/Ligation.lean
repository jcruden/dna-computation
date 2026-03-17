import Mathlib
import DnaComputation.DNA
import DnaComputation.Graph
import DnaComputation.Encoding

namespace DnaComputation

def ligate (s₁ s₂ : Strand) : Strand :=
  s₁ ++ s₂

def validLigation (s₁ s₂ s₃ : Strand) : Prop :=
  s₃ = ligate s₁ s₂

def ligationStep (s₁ s₂ s₃ : Strand) : Prop :=
  s₁.length ≥ halfLen ∧ s₂.length ≥ halfLen ∧
    s₁.drop (s₁.length - halfLen) = s₂.take halfLen ∧
    s₃ = s₁ ++ s₂.drop halfLen

def reachableStrand {V : Type} [VertexEncoding V] (G : Graph V) (s : Strand) : Prop :=
  ∃ w : List V, validPath G w ∧ encodesPath w s

end DnaComputation
