import Proofs.Generator.Code

/-!
Shared reasoning about phases. Equality of the weighted sum determines
Y on a full run. Its nonnegativity at the end of a phase, together with
feasibility of a single group at legal endpoints, suffices to realize
every intermediate debit.
-/

namespace VASS.Gen

open Action

def Prices.Good (A : Prices) := 0 ≤ A.m ∧ 0 ≤ A.t ∧ 0 ≤ A.p
def Balanced (A : Prices) (a : Bank) := a.OK ∧ A.slack a = 0

def Prices.fill (A : Prices) (m t p : ℚ) : Bank := (m,t,p,A.m*m + A.t*t + A.p*p)

theorem Prices.Good.fill_ok {A : Prices} (h : A.Good) {m t p : ℚ} (hm : 0 ≤ m)
    (ht : 0 ≤ t) (hp : 0 ≤ p) : Balanced A (A.fill m t p) :=
  ⟨⟨hm,ht,hp,add_nonneg (add_nonneg (mul_nonneg h.1 hm) (mul_nonneg h.2.1 ht))
    (mul_nonneg h.2.2 hp)⟩,sub_self _⟩

theorem Balanced.eq {A : Prices} {a : Bank} (h : Balanced A a) :
    a = A.fill a.m a.t a.park :=
  Bank.ext rfl rfl rfl (sub_eq_zero.mp h.2)

theorem Balanced.change {A B : Prices} {a : Bank} (h : Balanced A a)
    (e : A.due a = B.due a) : Balanced B a :=
  ⟨h.1,by rw [Prices.slack,← e];exact h.2⟩

theorem Full.spend {A : Prices} {a u : Bank} {P : Action Bank} {s : ℚ}
    (h : Full P u) (hp : A.Good) (ha : Balanced A a) (hu : A.slack u = 0)
    (hs : 0 ≤ s) (hm : 0 ≤ a.m+s*u.m) (ht : 0 ≤ a.t+s*u.t) (hb : 0 ≤ a.park+s*u.park) :
    Bulk P.star a (A.fill (a.m+s*u.m) (a.t+s*u.t) (a.park+s*u.park)) := by
  apply h.bulk (s := s) ha.1 (hp.fill_ok hm ht hb).1 hs
  refine Bank.ext rfl rfl rfl ?_
  rw [Bank.amt_add,Bank.amt_mul,show a.amt = A.due a from sub_eq_zero.mp ha.2,
    show u.amt = A.due u from sub_eq_zero.mp hu]
  simp only [Prices.fill,Prices.due,Bank.amt]
  ring

theorem Full.exhaust_m {A : Prices} {a u : Bank} {P : Action Bank}
    (h : Full P u) (hp : A.Good) (ha : Balanced A a) (hu : A.slack u = 0)
    (hm : u.m < 0) (ht : 0 ≤ u.t) (hb : 0 ≤ u.park) :
    ∃ b : Bank, Bulk P.star a b ∧ Balanced A b ∧ b.m = 0 ∧
      b.t = a.t + a.m/(-u.m)*u.t ∧ b.park = a.park + a.m/(-u.m)*u.park := by
  have hs := div_nonneg ha.1.1 (neg_nonneg.mpr hm.le)
  have he : a.m + a.m / (-u.m) * u.m = 0 := by
    field_simp [hm.ne]
    ring
  have ht' := add_nonneg ha.1.2.1 (mul_nonneg hs ht)
  have hb' := add_nonneg ha.1.2.2.1 (mul_nonneg hs hb)
  have hm' := ge_of_eq he
  exact ⟨_,h.spend hp ha hu hs hm' ht' hb',hp.fill_ok hm' ht' hb',he,rfl,rfl⟩

theorem Full.exhaust_t {A : Prices} {a u : Bank} {P : Action Bank}
    (h : Full P u) (hp : A.Good) (ha : Balanced A a) (hu : A.slack u = 0)
    (hm : 0 ≤ u.m) (ht : u.t < 0) (hb : 0 ≤ u.park) :
    ∃ b : Bank, Bulk P.star a b ∧ Balanced A b ∧ b.t = 0 ∧
      b.m = a.m + a.t/(-u.t)*u.m ∧ b.park = a.park + a.t/(-u.t)*u.park := by
  have hs := div_nonneg ha.1.2.1 (neg_nonneg.mpr ht.le)
  have he : a.t + a.t / (-u.t) * u.t = 0 := by
    field_simp [ht.ne]
    ring
  have hm' := add_nonneg ha.1.1 (mul_nonneg hs hm)
  have hb' := add_nonneg ha.1.2.2.1 (mul_nonneg hs hb)
  have ht' := ge_of_eq he
  exact ⟨_,h.spend hp ha hu hs hm' ht' hb',hp.fill_ok hm' ht' hb',he,rfl,rfl⟩

def unwind : Bank := (1,-1,0,0)
def unpack : Bank := (1,0,-1,0)
def gather : Action Bank := (flow unwind).star ;;ₐ (flow unpack).star

theorem gather_code : BCode (fun _ => gather) :=
  (BCode.flow unwind).star.seq (BCode.flow unpack).star

theorem unwind_safe {A : Prices} (he : A.m = A.t) : Safe (flow unwind).star A A := by
  apply Safe.star
  apply Safe.update
  · norm_num [unwind,Bank.scale,Bank.m,Bank.t,Bank.park]
  · simp [Prices.slack,Prices.due,unwind,Bank.amt,Bank.m,Bank.t,Bank.park,he]

theorem gather_safe (r : ℚ) : Safe gather (.flat r) (.flat r) := by
  apply (unwind_safe (A := .flat r) rfl).seq
  apply Safe.star
  apply Safe.update
  · norm_num [unpack,Bank.scale,Bank.m,Bank.t,Bank.park]
  · simp [Prices.slack,Prices.due,unpack,Bank.amt,Bank.m,Bank.t,Bank.park,Prices.flat]

theorem gather_full {a : Bank} (ha : a.OK) :
    Bulk gather a (a.scale,0,0,a.amt) := by
  let b : Bank := (a.m+a.t,0,a.park,a.amt)
  have hb : b.OK := ⟨add_nonneg ha.1 ha.2.1,le_rfl,ha.2.2⟩
  have hc : Bank.OK (a.scale,0,0,a.amt) := ⟨ha.scale_nn,le_rfl,le_rfl,ha.2.2.2⟩
  apply Bulk.seq (b := b)
  · apply (Full.flow unwind).bulk ha hb ha.2.1
    apply Bank.ext <;> simp [b,unwind,Bank.m,Bank.t,Bank.park,Bank.amt,Prod.smul_mk]
  · apply (Full.flow unpack).bulk hb hc ha.2.2.1
    apply Bank.ext <;> simp [b,unpack,Bank.scale,Bank.m,Bank.t,Bank.park,Bank.amt,Prod.smul_mk]

/-- Final deletion from t at the ordinary rate. -/
def deleteTariff : Tariff := ⟨0,-1,0,1⟩
def deleteT (l : Digits) := (tree deleteTariff l 1).star

theorem delete_code : BCode deleteT := (BCode.tree deleteTariff 1).star

theorem delete_safe {l : Digits} (hl : l ≠ []) {A : Prices} (he : A.t = rate l) :
    Safe (deleteT l) A A := by
  apply Safe.star
  constructor
  intro a b h ha
  obtain ⟨T,M,v,rfl,hb⟩ := (tree_ord _ _).sound h ha
  rw [Prices.slack_add,Bank.scale_add]
  refine ⟨hb,add_le_of_nonpos_right ?_,le_add_of_nonneg_right ?_⟩
  · simpa [Bank.scale,Tariff.eff,deleteTariff,Bank.m,Bank.t,Bank.park] using v.t
  · simp only [Prices.slack,Prices.due,Tariff.eff,deleteTariff,Bank.m,Bank.t,Bank.park,Bank.amt,he]
    linarith [v.ordinary hl]

theorem delete_full {l : Digits} (hl : l ≠ []) {A : Prices} (hp : A.Good) (he : A.t = rate l)
    {a : Bank} (ha : Balanced A a) :
    ∃ b : Bank, Bulk (deleteT l) a b ∧ Balanced A b ∧
      b.m = a.m ∧ b.t = 0 ∧ b.park = a.park := by
  have hq := q_pos hl
  have e : A.slack (deleteTariff.eff (q l) (p l)) = 0 := by
    simp [Prices.slack,Prices.due,Tariff.eff,deleteTariff,Bank.m,Bank.t,Bank.park,Bank.amt,he,
      rate,hq.ne']
  obtain ⟨b,h,hb,ht,hm,hp⟩ := (tree_ord _ _).full.exhaust_t hp ha e
    (by change 0 ≤ 0*q l; simp)
    (by change -1*q l < 0;linarith) (by change 0 ≤ 0*q l; simp)
  exact ⟨_,h,hb,by simpa [Tariff.eff,deleteTariff,Bank.m] using hm,ht,
    by simpa [Tariff.eff,deleteTariff,Bank.park] using hp⟩

theorem rate_mul {l : Digits} (hl : l ≠ []) : rate l * q l = p l :=
  div_mul_cancel₀ _ (q_pos hl).ne'

end VASS.Gen
