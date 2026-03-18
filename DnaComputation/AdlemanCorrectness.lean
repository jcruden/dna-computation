import DnaComputation.DNA
import DnaComputation.Ligation
import DnaComputation.Filtering

namespace DnaComputation

theorem adleman_soundness
    {V : Type} [Fintype V] [VertexEncoding V]
    (G : Graph V) (start finish : V) {s : Strand} :
    rawTubeReachable G s →
    survivesAllFilters (V := V) G start finish s →
    ∃ w : List V,
      encodesPath w s ∧
      isHamiltonian G w ∧
      w.head? = some start ∧
      w.getLast? = some finish := by
  intro _hReach hFilt
  rcases hFilt with ⟨w, hEnc, hPath, hStart, hFinish, hLen, hAll⟩
  have hPathNe : w ≠ [] := hPath.1
  have hLenPath : (encodePath w).length = vertexLen + halfLen * (w.length - 1) :=
    encodePath_length_of_ne hPathNe
  have hLenEq : vertexLen + halfLen * (w.length - 1) =
      vertexLen + halfLen * (Fintype.card V - 1) := by
    calc
      vertexLen + halfLen * (w.length - 1) = (encodePath w).length := by
        simp [hLenPath]
      _ = s.length := by
            simpa [encodesPath] using (congrArg List.length hEnc).symm
      _ = vertexLen + halfLen * (Fintype.card V - 1) := by
            simpa [hasDesiredLength, desiredStrandLength] using hLen
  have hWLen : w.length = Fintype.card V := by
    have hMulEq' := hLenEq
    have hPosW : 0 < w.length := by
      exact (List.length_pos_iff_ne_nil).2 hPathNe
    have hPosCard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨start⟩
    simp [vertexLen, halfLen] at hMulEq'
    omega
  have hNodup : w.Nodup :=
    nodup_of_containsAll_and_cardLength (V := V) w hAll hWLen
  refine ⟨w, hEnc, ?_, hStart, hFinish⟩
  exact ⟨hPath, hNodup, hWLen⟩

theorem adleman_completeness
    {V : Type} [Fintype V] [VertexEncoding V]
    (G : Graph V) [EdgeOverlapEncoding G] (start finish : V) :
    (∃ w : List V, isHamiltonian G w ∧
      w.head? = some start ∧ w.getLast? = some finish) →
    (∃ s : Strand, rawTubeReachable G s ∧ survivesAllFilters (V := V) G start finish s) := by
  intro hExists
  rcases hExists with ⟨w, hHam, hStart, hFinish⟩
  refine ⟨encodePath w, ?_, ?_⟩
  · exact rawTubeReachable_of_validPath (G := G) hHam.1
  · refine ⟨w, rfl, hHam.1, hStart, hFinish, ?_, ?_⟩
    ·
      unfold hasDesiredLength desiredStrandLength
      calc
        (encodePath w).length = vertexLen + halfLen * (w.length - 1) := by
          exact encodePath_length_of_ne hHam.1.1
        _ = vertexLen + halfLen * (Fintype.card V - 1) := by simp [hHam.2.2]
    · exact allVertices_of_hamiltonian (V := V) (G := G) w hHam

theorem adleman_soundness_experiment
    {V : Type} [Fintype V] [VertexEncoding V]
    (G : Graph V) (start finish : V) {s : Strand} :
    survivesExperiment (V := V) G start finish s →
    ∃ w : List V,
      encodesPath w s ∧
      isHamiltonian G w ∧
      w.head? = some start ∧
      w.getLast? = some finish := by
  intro hExp
  exact adleman_soundness G start finish hExp.1 hExp.2

theorem adleman_completeness_experiment
    {V : Type} [Fintype V] [VertexEncoding V]
    (G : Graph V) [EdgeOverlapEncoding G] (start finish : V) :
    (∃ w : List V, isHamiltonian G w ∧
      w.head? = some start ∧ w.getLast? = some finish) →
    (∃ s : Strand, survivesExperiment (V := V) G start finish s) := by
  intro h
  rcases adleman_completeness G start finish h with ⟨s, hChem, hFilt⟩
  exact ⟨s, ⟨hChem, hFilt⟩⟩

end DnaComputation
