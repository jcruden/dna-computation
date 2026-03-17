import Mathlib
import DnaComputation.Graph
import DnaComputation.DNA
import DnaComputation.Encoding
import DnaComputation.Ligation

namespace DnaComputation

theorem ligation_generates_path {V : Type} [VertexEncoding V] (G : Graph V) {s : Strand} :
    reachableStrand G s → ∃ w : List V, validPath G w ∧ encodesPath w s := by
  intro ⟨w, hw, hs⟩
  exact ⟨w, hw, hs⟩

theorem path_produces_strand {V : Type} [VertexEncoding V] (G : Graph V) (w : List V) :
    validPath G w → ∃ s : Strand, reachableStrand G s ∧ encodesPath w s := by
  intro hw
  use encodePath w
  constructor
  · exact ⟨w, hw, rfl⟩
  · rfl
end DnaComputation
