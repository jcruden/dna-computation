import Mathlib
import DnaComputation.Graph
import DnaComputation.DNA
import DnaComputation.Encoding
import DnaComputation.Filtering

namespace DnaComputation

lemma filtered_strand_is_hamiltonian {V : Type} [Fintype V] [VertexEncoding V]
    (G : Graph V) (s : Strand) : validSolution G s → ∃ w : List V, isHamiltonian G w := by
  intro ⟨w, _hEnc, hHam⟩
  exact ⟨w, hHam⟩

end DnaComputation
