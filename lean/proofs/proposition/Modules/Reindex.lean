import Bijection

open scoped BigOperators
namespace LagariasNorm
noncomputable section

-- Use r+1 literally in the fiber for easier transport.
def validVectors (n : ℕ) : Finset (Σ m : Fin n, Fin m.val → Fin (n-m.val-1+1)) :=
  Finset.univ.sigma fun m =>
    Finset.univ.filter (fun a => (countParts a).card ≤ n-m.val-1)

def validPartitions (n : ℕ) : Finset (Σ sz : ℕ, Nat.Partition sz) :=
  (Finset.range (n*n+1)).sigma fun sz =>
    Finset.univ.filter (fun p : Nat.Partition sz => perimeter p.parts = n)

def encode {n : ℕ} (a : Σ m : Fin n, Fin m.val → Fin (n-m.val-1+1)) :
    Σ sz : ℕ, Nat.Partition sz :=
  ⟨(build a.2).sum,⟨build a.2, fun h => build_pos a.2 _ h,rfl⟩⟩

lemma encode_mem {n : ℕ} (a : _) (ha : a ∈ validVectors n) :
    encode a ∈ validPartitions n := by
  obtain ⟨m,a⟩ := a
  simp [validVectors] at ha
  have hc := build_card a ha
  have hm := build_largest a
  have hb : ∀ x ∈ build a, x ≤ m.val+1 := by
    intro x hx
    rw [← hm]
    exact Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hx)
  have hs := Multiset.sum_le_card_nsmul (build a) (m.val+1) hb
  have hsz : (build a).sum ≤ n*n := by
    rw [hc] at hs
    exact hs.trans (Nat.mul_le_mul (by omega) (by omega))
  have hz : build a ≠ 0 := by
    intro he
    rw [he,Multiset.card_zero] at hc
    omega
  simp [validPartitions,encode,perimeter,hc,hm,hz]
  omega

lemma encode_inj {n : ℕ} (a b : Σ m : Fin n, Fin m.val → Fin (n-m.val-1+1))
    (h : encode a = encode b) : a = b := by
  obtain ⟨m,a⟩ := a
  obtain ⟨k,b⟩ := b
  have hb : build a = build b := congrArg (fun x : Σ sz : ℕ, Nat.Partition sz => x.2.parts) h
  have hm : m = k := by
    apply Fin.ext
    have h' := congrArg (fun s : Multiset ℕ => s.toFinset.sup id) hb
    rw [build_largest,build_largest] at h'
    omega
  subst k
  congr 1
  funext i
  apply Fin.ext
  have he := congrArg (Multiset.count (i.val+2)) hb
  simp only [build,Multiset.count_cons,Multiset.count_add,countParts_count,Multiset.count_replicate] at he
  simp at he
  omega

lemma sigma_parts_ext (a b : Σ sz : ℕ, Nat.Partition sz) (h : a.2.parts=b.2.parts) : a=b := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  have hij : i=j := by rw [← p.parts_sum,← q.parts_sum,h]
  subst j
  exact congrArg (Sigma.mk i) (Nat.Partition.ext h)

lemma encode_surj {n : ℕ} (hn : 1 < n) (p : _) (hp : p ∈ validPartitions n) :
    ∃ a ∈ validVectors n, encode a = p := by
  obtain ⟨sz,p⟩ := p
  simp [validPartitions] at hp
  have hc : p.parts.card ≠ 0 := by
    intro he
    simp [perimeter,he] at hp
    omega
  let l := p.parts.toFinset.sup id
  have hmem : l ∈ p.parts := by
    have hne : p.parts.toFinset.Nonempty := by simpa [Finset.nonempty_iff_ne_empty,Multiset.toFinset_eq_empty] using hc
    simpa [l] using Finset.sup_mem_of_nonempty (f := id) hne
  have hpos := p.parts_pos hmem
  have hper : l+p.parts.card-1 = n := by simpa [perimeter,hc,l] using hp.2
  let m : Fin n := ⟨l-1,by omega⟩
  have hm : m.val+1=l := by dsimp [m]; omega
  let r := n-m.val-1
  let s := p.parts.erase l
  have hs : s.card=r := by
    dsimp [s,r,m]
    rw [Multiset.card_erase_of_mem hmem]
    simp only [Nat.pred_eq_sub_one]
    omega
  obtain ⟨a,ha,he⟩ := parts_reconstruct m.val r s hs
    (fun x hx => p.parts_pos (Multiset.mem_of_mem_erase hx))
    (fun x hx => by rw [hm]; exact Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hx)))
  refine ⟨⟨m,a⟩,by simpa [validVectors,r] using ha,?_⟩
  have hb : build a = p.parts := by
    rw [build,hm,← he]
    exact Multiset.cons_erase hmem
  exact sigma_parts_ext _ _ hb

end
end LagariasNorm
