import Proofs.Upper.RankEases.Basic

/-! Omit all tests on an isolated pivot. The pivot and the piece
immediately before it consume at least one full travel allowance. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W : Finset (Fin d)} {L n m k F : ℕ} {A : ℝ}


namespace SpareEases

variable {t : ℕ}

theorem prepend (hc : Controls K T L t) (hl : 0 < L) (ht : 0 < rankOn K T)
    (hx : x ∈ K) (hm : ∀ z ∈ p, z ∈ K) (hp : Paid T x p)
    (hv : L * travel T p ≤ mass T x) (hq : SpareEases K T t (x+p.sum) q n) :
    ∃ k ≤ n+1, SpareEases K T t x (p++q) k := by
  by_cases he : p = []
  · subst p
    simp only [List.sum_nil,add_zero] at hq
    exact ⟨n,Nat.le_succ _,hq⟩
  obtain ⟨R,hR,hr,hf,hb⟩ := drop hc hl ht hx hp hv
  exact ⟨n+1,le_rfl,.cons he hR hr hx hm hf (.inr hb) (hp.sub hR.1) hq⟩

theorem one (hc : Controls K T L t) (hl : 0 < L) (ht : 0 < rankOn K T)
    (hx : x ∈ K) (hm : ∀ z ∈ p, z ∈ K) (hp : Paid T x p)
    (hv : L * travel T p ≤ mass T x) :
    ∃ n ≤ 1, SpareEases K T t x p n := by
  simpa only [List.append_nil] using prepend hc hl ht hx hm hp hv
    (.nil _ (K.add_mem hx (RankEases.sum_mem hm)))

theorem pivot {a : Stock d} (hc : Controls K T L t) (hl : 0 < L) (ht : 0 < rankOn K T)
    (hx : x ∈ K) (hm : ∀ z ∈ u++a::q, z ∈ K) (hp : Paid T x (u++a::q))
    (hu : L * travel T u ≤ mass T x) (hq : SpareEases K T t (x+(u++[a]).sum) q n) :
    ∃ k ≤ n+2, SpareEases K T t x (u++a::q) k := by
  have hn : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,rank_empty] at ht
    exact lt_irrefl _ ht
  have he : (∅ : Finset (Fin d)) ⊂ T := Finset.empty_ssubset.mpr hn
  have he' : rankOn K ∅ < rankOn K T := by rw [rank_empty];exact ht
  have hb : Paid T (x+u.sum) [a] := Paid.first (q := q) hp.last
  have hm' : ∀ z ∈ u, z ∈ K := fun z hz => hm _ (List.mem_append_left _ hz)
  have ha : ∀ z ∈ [a], z ∈ K := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact hm _ (List.mem_append_right _ (List.mem_cons_self ..))
  rw [List.sum_append,← add_assoc] at hq
  have hq' : SpareEases K T t (x+u.sum) (a::q) (n+1) :=
    .cons (p := [a]) (by simp) he he' (K.add_mem hx (RankEases.sum_mem hm')) ha
      (by simpa using hb.isolated) (.inl ⟨rfl,rfl⟩) (hb.sub he.1) hq
  exact prepend hc hl ht hx hm' hp.first hu hq'

theorem rank_count {x : Stock d} {p : List (Stock d)} (hc : Controls K T L t) (hl : 0 < L) (ht : 0 < rankOn K T)
    (hx : x ∈ K) (hm : ∀ z ∈ p, z ∈ K) (ha : 0 ≤ A)
    (hp : Paid T x p) (hf : Ledger.Floor T x p A) :
    ∃ n, SpareEases K T t x p n ∧ n*A ≤ A + 2*(L * travel T p) := by
  by_cases h : L * travel T p ≤ A
  · obtain ⟨n,hn,he⟩ := one hc hl ht hx hm hp (h.trans hf.start)
    have hn' : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    have hv := mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (travel_nonneg T p)
    exact ⟨n,he,by linarith only [mul_le_mul_of_nonneg_right hn' ha,hv]⟩
  obtain ⟨u,a,q,rfl,hu,hv⟩ := Ledger.pivot ha (lt_of_not_ge h)
  have hp' : Paid T x ((u++[a])++q) := by simpa using hp
  have hf' : Ledger.Floor T x ((u++[a])++q) A := by simpa using hf
  have hm' : ∀ z ∈ (u++[a])++q, z ∈ K := by simpa using hm
  have hy := RankEases.cut_mem hx hm' (List.prefix_append _ _)
  obtain ⟨n,he,hn⟩ := rank_count hc hl ht hy
    (fun _ hz => hm' _ (List.mem_append_right _ hz)) ha hp'.last hf'.last
  obtain ⟨k,hk,hk'⟩ := pivot hc hl ht hx hm hp (hu.trans hf.start) he
  have hk'' : (k : ℝ) ≤ n+2 := by exact_mod_cast hk
  refine ⟨k,hk',?_⟩
  rw [show u++a::q = (u++[a])++q by simp,travel_append,mul_add]
  linarith only [hv,hn,mul_le_mul_of_nonneg_right hk'' ha]
termination_by p.length
decreasing_by
  subst p
  rw [List.length_append,List.length_cons]
  omega

end SpareEases
end VASS.Ordinary.Raw.Terminal.Redemption
