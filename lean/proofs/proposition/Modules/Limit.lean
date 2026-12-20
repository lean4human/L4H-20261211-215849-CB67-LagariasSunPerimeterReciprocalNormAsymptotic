import Tail

open scoped BigOperators
open Filter Topology
namespace LagariasNorm
noncomputable section

lemma mass_nonneg (m r : ℕ) : 0 ≤ mass m r := by
  unfold mass
  apply Finset.sum_nonneg
  intro a ha
  split_ifs
  · rw [norm_weight]
    exact Finset.prod_nonneg fun i _ => factor_nonneg _ _
  · rfl

lemma deficit_bound {n : ℕ} (hn : 1 < n) {b : ℕ} (hb : b ≤ n) :
    0 ≤ 1-W n/(n:ℝ) ∧
    1-W n/(n:ℝ) ≤ (b:ℝ)/n + 2*(n:ℝ)*(2/3)^(b+1) := by
  let f (m : ℕ) : ℝ := 1-mass m (n-m-1)
  have ht : (n:ℝ)-W n = ∑ m ∈ Finset.range n, f m := by
    rw [W_eq n hn,← Fin.sum_univ_eq_sum_range]
    simp [f, Finset.sum_sub_distrib]
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  constructor
  · rw [← div_self hpos.ne',← sub_div,ht]
    exact div_nonneg (Finset.sum_nonneg fun m _ => sub_nonneg.mpr (mass_bounds m _).1) hpos.le
  · have he : (n:ℝ)-W n ≤ (b:ℝ)+(n:ℝ)*(2*(n:ℝ)*(2/3)^(b+1)) := by
      rw [ht,← Nat.sub_add_cancel hb,Finset.sum_range_add]
      have hfirst : ∑ m ∈ Finset.range (n-b), f m ≤ (n:ℝ)*(2*(n:ℝ)*(2/3)^(b+1)) := by
        calc
          _ ≤ ∑ _m ∈ Finset.range (n-b), 2*(n:ℝ)*(2/3)^(b+1) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm' := Finset.mem_range.mp hm
            have h1 : (1/2:ℝ)^(n-m-1+1) ≤ (2/3:ℝ)^(b+1) := by
              apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 2/3) _)
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h2 : (2/3:ℝ)^(n-m-1+1) ≤ (2/3:ℝ)^(b+1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hmle : (m:ℝ)+1 ≤ n := by exact_mod_cast (by omega : m+1 ≤ n)
            have hmle' : (m:ℝ) ≤ n := by linarith
            have hval := (mass_bounds m (n-m-1)).2
            have ha := mul_le_mul h1 hmle' (Nat.cast_nonneg m) (by positivity : 0 ≤ (2/3:ℝ)^(b+1))
            have hb' := mul_le_mul h2 hmle (by positivity : 0 ≤ (m:ℝ)+1) (by positivity : 0 ≤ (2/3:ℝ)^(b+1))
            dsimp [f]
            linarith
          _ ≤ _ := by
            simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n b) (by positivity)
      have hlast : ∑ m ∈ Finset.range b, f (n-b+m) ≤ (b:ℝ) := by
        calc
          _ ≤ ∑ _m ∈ Finset.range b, (1:ℝ) := Finset.sum_le_sum fun m _ => by
            dsimp [f]
            linarith [mass_nonneg (n-b+m) (n-(n-b+m)-1)]
          _ = _ := by simp
      rw [Nat.sub_add_cancel hb]
      linarith
    calc
      1-W n/(n:ℝ) = ((n:ℝ)-W n)/(n:ℝ) := by rw [sub_div, div_self hpos.ne']
      _ ≤ _ := (div_le_iff₀ hpos).mpr (by
        have hh : (b:ℝ)/(n:ℝ)*(n:ℝ) = b := div_mul_cancel₀ _ hpos.ne'
        calc
          _ ≤ _ := he
          _ = _ := by rw [add_mul,hh]; ring)

lemma trend (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => 2*(n:ℝ)*(2/3)^(n/k+1)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => n/k) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro x
    refine ⟨x*k,?_⟩
    intro n hn
    exact (Nat.le_div_iff_mul_le hk).mpr hn
  have hsmall : Tendsto (fun m : ℕ => ((m:ℝ)+1)*(2/3)^(m+1)) atTop (𝓝 0) := by
    convert (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).comp
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id) using 1
    ext n
    simp
  have hupper : Tendsto (fun n : ℕ => (2*(k:ℝ))*(((n/k:ℕ):ℝ)+1)*(2/3)^(n/k+1)) atTop (𝓝 0) := by
    convert (hsmall.comp hdiv).const_mul (2*(k:ℝ)) using 1
    · ext n
      dsimp
      ring
    · simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    positivity
  · intro n
    have h : n < (n/k+1)*k := by simpa only [Nat.mul_comm k] using Nat.lt_mul_div_succ n hk
    have hh : (n:ℝ) ≤ ((n/k:ℕ):ℝ)*k+k := by exact_mod_cast (by rw [Nat.add_mul,one_mul] at h; exact h.le)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith

lemma ratio_limit : Filter.Tendsto (fun n : ℕ => W n/(n:ℝ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hk0 : 0 < k := by
    exact Nat.cast_pos.mp (lt_trans (by positivity : 0 < 2/ε) hk)
  have hk' : 1/(k:ℝ) < ε/2 := by
    apply (div_lt_iff₀ (by exact_mod_cast hk0)).mpr
    have hh := (div_lt_iff₀ hε).mp hk
    nlinarith
  have ht : ∀ᶠ n : ℕ in atTop, 2*(n:ℝ)*(2/3)^(n/k+1) < ε/2 :=
    (trend k hk0).eventually_lt tendsto_const_nhds (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  refine ⟨max N 2,?_⟩
  intro n hn
  have hn1 : 1 < n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd : ((n/k:ℕ):ℝ)/(n:ℝ) ≤ 1/(k:ℝ) := by
    apply (div_le_div_iff₀ hn0 (by exact_mod_cast hk0)).mpr
    rw [one_mul]
    exact_mod_cast Nat.div_mul_le_self n k
  have hb := deficit_bound hn1 (Nat.div_le_self n k)
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hb.1])]
  linarith [hN n (by omega)]

end
end LagariasNorm
