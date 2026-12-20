import Target

open scoped BigOperators
namespace LagariasNorm
noncomputable section

def perimeter (s : Multiset ℕ) : ℕ :=
    if s.card=0 then 1 else s.toFinset.sup id+s.card-1

def W (n : ℕ) : ℝ :=
  ∑ size ∈ Finset.range (n*n+1), ∑ p : Nat.Partition size,
    if perimeter p.parts=n then 1/(p.parts.prod:ℝ) else 0

def countParts {m r : ℕ} (a : Fin m → Fin (r+1)) : Multiset ℕ :=
  ∑ i : Fin m, Multiset.replicate (a i).val (i.val+2)

lemma countParts_card {m r : ℕ} (a : Fin m → Fin (r+1)) :
    (countParts a).card = ∑ i : Fin m, (a i).val := by
  simp [countParts,Multiset.card_sum]

lemma countParts_count {m r : ℕ} (a : Fin m → Fin (r+1)) (i : Fin m) :
    (countParts a).count (i.val+2) = (a i).val := by
  classical
  rw [countParts]
  have he : ∀ S : Finset (Fin m), (∑ j ∈ S, Multiset.replicate (a j).val (j.val+2)).count (i.val+2) = ∑ j ∈ S, (Multiset.replicate (a j).val (j.val+2)).count (i.val+2) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simp [Finset.sum_insert hj,Multiset.count_add,ih]
  rw [he]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Multiset.count_replicate]
    have hn : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [hn]
  · simp

lemma countParts_mem {m r : ℕ} (a : Fin m → Fin (r+1)) {x : ℕ}
    (hx : x ∈ countParts a) : 2 ≤ x ∧ x ≤ m+1 := by
  rw [countParts,Multiset.mem_sum] at hx
  obtain ⟨i,hi,hx⟩ := hx
  have h := Multiset.eq_of_mem_replicate hx
  omega

lemma countParts_prod {m r : ℕ} (a : Fin m → Fin (r+1)) :
    (countParts a).prod = ∏ i : Fin m, (i.val+2)^(a i).val := by
  simp [countParts,Multiset.prod_sum]

def build {m r : ℕ} (a : Fin m → Fin (r+1)) : Multiset ℕ :=
  (m+1) ::ₘ (countParts a + Multiset.replicate (r-(countParts a).card) 1)

lemma build_card {m r : ℕ} (a : Fin m → Fin (r+1)) (h : (countParts a).card≤r) :
    (build a).card=r+1 := by
  simp [build]
  omega

lemma build_pos {m r : ℕ} (a : Fin m → Fin (r+1)) : ∀ x∈build a, 0<x := by
  intro x hx
  change x ∈ (m+1) ::ₘ (countParts a + Multiset.replicate (r-(countParts a).card) 1) at hx
  rw [Multiset.mem_cons,Multiset.mem_add] at hx
  rcases hx with h|h
  · omega
  · rcases h with h|h
    · have h' := countParts_mem a h
      omega
    · have h' := Multiset.eq_of_mem_replicate h
      omega

lemma build_largest {m r : ℕ} (a : Fin m → Fin (r+1)) :
    (build a).toFinset.sup id=m+1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    change x ∈ (m+1) ::ₘ (countParts a + Multiset.replicate (r-(countParts a).card) 1) at hx
    rw [Multiset.mem_cons,Multiset.mem_add] at hx
    change x ≤ m+1
    rcases hx with h|h
    · omega
    · rcases h with h|h
      · have h' := countParts_mem a h
        omega
      · have h' := Multiset.eq_of_mem_replicate h
        omega
  · apply Finset.le_sup (f := id)
    simp [build]

lemma build_prod {m r : ℕ} (a : Fin m → Fin (r+1)) :
    (build a).prod=(m+1)*∏ i : Fin m, (i.val+2)^(a i).val := by
  simp [build,countParts_prod]

end
end LagariasNorm
