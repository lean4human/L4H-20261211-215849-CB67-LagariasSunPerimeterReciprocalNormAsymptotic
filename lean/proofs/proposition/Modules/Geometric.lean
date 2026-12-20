import Weight

open scoped BigOperators
namespace LagariasNorm
noncomputable section

def q (i : ℕ) : ℝ := 1 / (i+2 : ℝ)

lemma q_nonneg (i : ℕ) : 0 ≤ q i := by unfold q; positivity
lemma q_le_half (i : ℕ) : q i ≤ 1/2 := by
  unfold q
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith [(Nat.cast_nonneg i : 0 ≤ (i:ℝ))]

lemma norm_prod (m : ℕ) : ∏ i : Fin m, (1-q i.val) = 1/(m+1 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    unfold q
    field_simp
    ring

def factor (i k : ℕ) : ℝ := (1-q i)*(q i)^k

lemma factor_nonneg (i k : ℕ) : 0 ≤ factor i k := by
  unfold factor
  exact mul_nonneg (by linarith [q_le_half i]) (pow_nonneg (q_nonneg i) _)

lemma norm_weight {m r : ℕ} (a : Fin m → Fin (r+1)) :
    weight a = ∏ i : Fin m, factor i.val (a i).val := by
  unfold factor weight q
  rw [Finset.prod_mul_distrib]
  have h := norm_prod m
  unfold q at h
  push_cast at h ⊢
  rw [h]

lemma factor_sum (i r : ℕ) :
    ∑ k : Fin (r+1), factor i k.val = 1-(q i)^(r+1) := by
  unfold factor
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul_neg]

lemma factor_sum_nonneg (i r : ℕ) :
    0 ≤ ∑ k : Fin (r+1), factor i k.val :=
  Finset.sum_nonneg fun k _ => factor_nonneg i k.val

lemma factor_sum_le_one (i r : ℕ) :
    ∑ k : Fin (r+1), factor i k.val ≤ 1 := by
  rw [factor_sum]
  linarith [pow_nonneg (q_nonneg i) (r+1)]

lemma all_mass {m r : ℕ} :
    ∑ a : Fin m → Fin (r+1), weight a = ∏ i : Fin m, (1-(q i.val)^(r+1)) := by
  simp_rw [norm_weight, ← factor_sum]
  exact (Fintype.prod_sum (fun (i : Fin m) (k : Fin (r+1)) => factor i.val k.val)).symm

lemma all_mass_le_one (m r : ℕ) :
    ∑ a : Fin m → Fin (r+1), weight a ≤ 1 := by
  rw [all_mass]
  apply Finset.prod_le_one₀
  · intro i hi
    rw [← factor_sum]
    exact factor_sum_nonneg _ _
  · intro i hi
    rw [← factor_sum]
    exact factor_sum_le_one _ _

lemma all_mass_lower (m r : ℕ) :
    1-(m:ℝ)*(1/2)^(r+1) ≤ ∑ a : Fin m → Fin (r+1), weight a := by
  rw [all_mass]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have hq : q m ^ (r+1) ≤ (1/2:ℝ)^(r+1) :=
      pow_le_pow_left₀ (q_nonneg _) (q_le_half _) _
    have h1 : 0 ≤ 1-q m^(r+1) := by rw [← factor_sum]; exact factor_sum_nonneg _ _
    have h2 := mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (r+1))) (pow_nonneg (q_nonneg m) (r+1))]

end
end LagariasNorm
