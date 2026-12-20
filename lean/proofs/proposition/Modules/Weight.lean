import Reindex

open scoped BigOperators
namespace LagariasNorm
noncomputable section

def weight {m r : ℕ} (a : Fin m → Fin (r+1)) : ℝ :=
  1 / ((m+1 : ℕ) : ℝ) * ∏ i : Fin m, (1 / ((i.val+2 : ℕ) : ℝ))^(a i).val

def mass (m r : ℕ) : ℝ :=
  ∑ a : Fin m → Fin (r+1), if (countParts a).card ≤ r then weight a else 0

lemma W_eq (n : ℕ) (hn : 1 < n) :
    W n = ∑ m : Fin n, mass m.val (n-m.val-1) := by
  classical
  unfold W mass
  simp only [← Finset.sum_filter]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  change (∑ p ∈ validPartitions n, 1 / (p.2.parts.prod : ℝ)) =
    ∑ a ∈ validVectors n, weight a.2
  symm
  apply Finset.sum_bij (fun a _ => encode a)
  · exact encode_mem
  · intros
    apply encode_inj
    assumption
  · intro p hp
    obtain ⟨a, ha, he⟩ := encode_surj hn p hp
    exact ⟨a, ha, he⟩
  · intro a ha
    change weight a.2 = 1 / ((build a.2).prod : ℝ)
    rw [build_prod]
    push_cast
    simp [weight,div_eq_mul_inv,Finset.prod_inv_distrib,mul_comm,inv_pow]

end
end LagariasNorm
