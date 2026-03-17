import Mathlib
import DnaComputation.Graph
import DnaComputation.DNA
import DnaComputation.Encoding
import DnaComputation.Ligation
import DnaComputation.Filtering
import DnaComputation.Hamiltonian

namespace DnaComputation

theorem Adleman_correct {V : Type} [Fintype V] [VertexEncoding V] (G : Graph V) :
    (∃ w : List V, isHamiltonian G w) ↔
    (∃ s : Strand, reachableStrand G s ∧ validSolution G s) := by
  constructor
  · intro ⟨w, hHam⟩
    use encodePath w
    constructor
    · exact ⟨w, hHam.1, rfl⟩
    · exact ⟨w, rfl, hHam⟩
  · intro ⟨_s, _hReach, hSol⟩
    exact filtered_strand_is_hamiltonian G _s hSol

end DnaComputation
