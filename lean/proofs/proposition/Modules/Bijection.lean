import Counts

open scoped BigOperators
namespace LagariasNorm
noncomputable section

lemma parts_reconstruct (m r : ℕ) (s : Multiset ℕ)
    (hs : s.card=r) (hpos : ∀ x ∈ s, 0 < x) (hmax : ∀ x ∈ s, x ≤ m+1) :
    ∃ a : Fin m → Fin (r+1), (countParts a).card ≤ r ∧
      s = countParts a + Multiset.replicate (r-(countParts a).card) 1 := by
  classical
  let a : Fin m → Fin (r+1) := fun i => ⟨s.count (i.val+2),by have h:=Multiset.count_le_card (i.val+2) s; omega⟩
  have h1 : countParts a = s.filter (fun x => x ≠ 1) := by
    apply Multiset.ext.mpr
    intro x
    by_cases hx : 2 ≤ x ∧ x ≤ m+1
    · let i : Fin m := ⟨x-2,by omega⟩
      have hi : i.val+2=x := by dsimp [i]; omega
      rw [← hi,countParts_count,Multiset.count_filter]
      simp [a]
    · have hz : x ∉ countParts a := fun hh => hx (countParts_mem a hh)
      rw [Multiset.count_eq_zero_of_notMem hz]
      rw [Multiset.count_filter]
      by_cases he : x=1
      · simp [he]
      · have hn : x ∉ s := fun h => hx ⟨by have := hpos x h; omega,hmax x h⟩
        simp [Multiset.count_eq_zero_of_notMem hn]
  have hcard : (countParts a).card ≤ r := by
    rw [h1,← hs]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  refine ⟨a,hcard,?_⟩
  have hdecomp : s = s.filter (fun x => x ≠ 1) + s.filter (fun x => x=1) := by
    rw [← Multiset.filter_add_not (p := fun x => x ≠ 1) s]
    simp
  -- The card of the ones filter is the leftover count.
  have hcount := congrArg Multiset.card hdecomp
  rw [Multiset.card_add,hs,← h1] at hcount
  have hrep' : (s.filter (fun x => x=1)).card=r-(countParts a).card := by omega
  have hrep'' : s.filter (fun x => x=1)=Multiset.replicate (r-(countParts a).card) 1 := by
    rw [← hrep']
    exact Multiset.eq_replicate_card.mpr (fun x hx => (Multiset.mem_filter.mp hx).2)
  rw [hdecomp,← h1,hrep'']

end
end LagariasNorm
