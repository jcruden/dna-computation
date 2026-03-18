import DnaComputation.DNA
import DnaComputation.Ligation

namespace DnaComputation

def desiredStrandLength {V : Type} [Fintype V] [VertexEncoding V] : ℕ :=
  vertexLen + halfLen * (Fintype.card V - 1)

def hasDesiredLength {V : Type} [Fintype V] [VertexEncoding V] (s : Strand) : Prop :=
  s.length = desiredStrandLength (V := V)

def survivesAllFilters {V : Type} [Fintype V] [VertexEncoding V]
    (G : Graph V) (start finish : V) (s : Strand) : Prop :=
  ∃ w : List V,
    encodesPath w s ∧
    validPath G w ∧
    w.head? = some start ∧ -- correct start
    w.getLast? = some finish ∧ -- correct end
    hasDesiredLength (V := V) s ∧
    (∀ v : V, v ∈ w) -- contains all vertices

def survivesExperiment {V : Type} [Fintype V] [VertexEncoding V]
    (G : Graph V) (start finish : V) (s : Strand) : Prop :=
  rawTubeReachable G s ∧ survivesAllFilters (V := V) G start finish s

lemma allVertices_of_hamiltonian {V : Type} [Fintype V] [VertexEncoding V]
    (G : Graph V) (w : List V) (hHam : isHamiltonian (V := V) (G := G) w) :
    ∀ v : V, v ∈ w := by
  classical
  rcases hHam with ⟨_hPath, hNodup, hLen⟩
  have hCard : w.toFinset.card = Fintype.card V := by
    simpa [List.toFinset_card_of_nodup hNodup] using hLen
  have hUniv : w.toFinset = (Finset.univ : Finset V) :=
    (Finset.card_eq_iff_eq_univ w.toFinset).1 hCard
  intro v
  have : v ∈ w.toFinset := by simp [hUniv]
  exact (List.mem_toFinset).1 this

lemma nodup_of_containsAll_and_cardLength {V : Type} [Fintype V] [VertexEncoding V]
    (w : List V) (hAll : ∀ v : V, v ∈ w) (hLen : w.length = Fintype.card V) :
    w.Nodup := by
  classical
  have hSubset : (Finset.univ : Finset V) ⊆ w.toFinset := by
    intro v _hv
    exact (List.mem_toFinset).2 (hAll v)
  have hCardGe : Fintype.card V ≤ w.toFinset.card := by
    simpa using Finset.card_le_card hSubset
  have hCardLe : w.toFinset.card ≤ w.length := List.toFinset_card_le w
  have hCardEq : w.toFinset.card = w.length := by omega
  have hDedupToFinset : w.dedup.toFinset = w.toFinset := by
    ext v
    simp [List.mem_dedup, List.mem_toFinset]
  have hDedupCard : w.dedup.length = w.length := by
    have hNodupDedup : w.dedup.Nodup := List.nodup_dedup w
    calc
      w.dedup.length = w.dedup.toFinset.card := by
        symm
        exact List.toFinset_card_of_nodup hNodupDedup
      _ = w.toFinset.card := by simp [hDedupToFinset]
      _ = w.length := hCardEq
  have hSub : w.dedup.Sublist w := List.dedup_sublist w
  have hEq : w.dedup = w := hSub.eq_of_length hDedupCard
  exact (List.dedup_eq_self).1 hEq

end DnaComputation
