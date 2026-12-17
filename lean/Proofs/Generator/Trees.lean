import Proofs.Generator.Loss
import Proofs.Generator.Bulk

/-!
Depth-first traversals. At each internal node the first child is marked.
The b extra compulsory children and the children of the read are ordinary.
At the top, the parent charge and its first leaf charge can be combined.
All three scale changes are made per level-L visit, and the debit of Y is
made per leaf.
-/

namespace VASS.Gen

open Action

structure Tariff where
  m : ℚ
  t : ℚ
  p : ℚ
  y : ℚ

def Tariff.eff (f : Tariff) (T M : ℚ) : Bank := (f.m*T, f.t*T, f.p*T, -(f.y*M))

theorem Tariff.add (f : Tariff) (T U M N : ℚ) :
    f.eff (T+U) (M+N) = f.eff T M + f.eff U N := by
  simp only [eff,Prod.mk_add_mk,mul_add,neg_add]

theorem Tariff.mul (f : Tariff) (r T M : ℚ) :
    f.eff (r*T) (r*M) = r • f.eff T M := by
  simp only [eff,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

private theorem sandwiched {x r t s : ℚ} (h : 0 ≤ x) (h' : 0 ≤ x + r*(t+s))
    (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ x + r*t := by
  rcases le_total 0 r with he | he
  · positivity
  · linarith [mul_nonpos_of_nonpos_of_nonneg he hs]

theorem Tariff.prefix (f : Tariff) {a : Bank} {T U M N : ℚ} (ha : a.OK)
    (hb : Bank.OK (a + f.eff (T+U) (M+N))) (ht : 0 ≤ T) (hu : 0 ≤ U)
    (hm : 0 ≤ M) (hn : 0 ≤ N) : Bank.OK (a + f.eff T M) := by
  refine ⟨sandwiched ha.1 hb.1 ht hu,sandwiched ha.2.1 hb.2.1 ht hu,
    sandwiched ha.2.2.1 hb.2.2.1 ht hu,?_⟩
  have h : 0 ≤ a.amt + -(f.y*(M+N)) := hb.2.2.2
  rw [← neg_mul] at h
  change 0 ≤ a.amt + -(f.y*M)
  rw [← neg_mul]
  exact sandwiched ha.2.2.2 h hm hn

/-- A traversal with ideal counts Q,P and a debit estimate for every exit. -/
structure Packet (f : Tariff) (l : Digits) (Q P : ℚ) (R : Action Bank) : Prop where
  q : 0 ≤ Q
  p : 0 ≤ P
  sound : ∀ ⦃a b⦄, R a b → Bank.OK a →
    ∃ T M, Visits l Q P T M ∧ b = a + f.eff T M ∧ b.OK
  full : Full R (f.eff Q P)

namespace Packet

variable {l : Digits} {f : Tariff} {Q P U V : ℚ} {R S : Action Bank}

theorem atom (f : Tariff) (l : Digits) (hQ : 0 ≤ Q) (hP : 0 ≤ P) :
    Packet f l Q P (flow (f.eff Q P)) :=
  ⟨hQ,hP,fun _ _ h _ => ⟨_,_,Visits.full hQ hP,h⟩,Full.flow _⟩

theorem skip (f : Tariff) (l : Digits) : Packet f l 0 0 Eq := by
  have hz : f.eff 0 0 = 0 := by simp [Tariff.eff]
  refine ⟨le_rfl,le_rfl,?_,?_⟩
  · rintro a _ rfl h
    exact ⟨0,0,Visits.full le_rfl le_rfl,by rw [hz,add_zero],h⟩
  · rintro a _ _ _ rfl
    rw [hz,add_zero]

theorem deeper (h : Packet f l Q P R) (x : ℕ) : Packet f (x::l) Q P R := by
  refine ⟨h.q,h.p,?_,h.full⟩
  intro a b e ha
  obtain ⟨t,m,v,hb,hb'⟩ := h.sound e ha
  exact ⟨_,_,⟨v.t,v.m,.deeper x v.loss⟩,hb,hb'⟩

theorem seq (h : Packet f l Q P R) (g : Packet f l U V S) :
    Packet f l (Q+U) (P+V) (R.seq S) := by
  refine ⟨add_nonneg h.q g.q,add_nonneg h.p g.p,?_,?_⟩
  · rintro a b ⟨c,e,d⟩ ha
    obtain ⟨t,m,v,hc,hc'⟩ := h.sound e ha
    obtain ⟨u,n,w,hb,hb'⟩ := g.sound d hc'
    refine ⟨t+u,m+n,⟨add_nonneg v.t w.t,add_nonneg v.m w.m,?_⟩,?_,hb'⟩
    · rw [show Q+U-(t+u) = Q-t+(U-u) by ring,show P+V-(m+n) = P-m+(V-n) by ring]
      exact v.loss.add w.loss
    · rw [hb,hc,add_assoc,Tariff.add]
  · rw [Tariff.add]
    apply h.full.seq g.full
    intro a ha hb
    rw [← Tariff.add] at hb
    exact f.prefix ha hb h.q g.q h.p g.p

theorem copies (h : Packet f l Q P R) (n : ℕ) : Packet f l (n*Q) (n*P) (R.rep n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,rep]
    exact skip _ _
  | succ n ih =>
    rw [Nat.cast_succ,add_comm (n:ℚ),add_mul,add_mul,one_mul,one_mul]
    exact h.seq ih

theorem read {l : Digits} (h : Packet f l (Gen.q l) (Gen.p l) R) (x : ℕ)
    {y : ℕ} (hy : x ≤ y) :
    Packet f (y::l) (x*Gen.q l) (x*Gen.p l) (R.bounded x) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h.q,mul_nonneg (Nat.cast_nonneg _) h.p,?_,?_⟩
  · rintro a b ⟨n,hn,e⟩ ha
    obtain ⟨t,m,v,hb,hb'⟩ := (h.copies n).sound e ha
    refine ⟨t,m,⟨v.t,v.m,?_⟩,hb,hb'⟩
    by_cases he : y = 0
    · have hnx : n = x := by omega
      subst n
      exact .deeper _ v.loss
    · have he' := (Loss.root l (Nat.pos_of_ne_zero he)).many (x-n)
      rw [Nat.cast_sub hn] at he'
      convert he'.add (.deeper y v.loss) using 1 <;> ring
  · rw [Tariff.mul]
    exact h.full.bounded x

end Packet

def tree (f : Tariff) : Digits → ℕ → Action Bank
  | [],0 => flow (f.eff 1 1)
  | [],_+1 => flow (f.eff 0 1)
  | x::l,b => tree f l 0 ;;ₐ (tree f l 1).rep b ;;ₐ (tree f l 1).bounded x

theorem tree_pair (f : Tariff) (l : Digits) :
    Packet f l (qm l) (pm l) (tree f l 0) ∧ Packet f l (q l) (p l) (tree f l 1) := by
  induction l with
  | nil =>
    exact ⟨Packet.atom f [] zero_le_one zero_le_one,Packet.atom f [] le_rfl zero_le_one⟩
  | cons x l ih =>
    obtain ⟨a,b⟩ := ih
    have H (i : ℕ) := (a.deeper x).seq (((b.copies i).deeper x).seq (b.read x le_rfl))
    constructor
    · simpa only [Nat.cast_zero,zero_mul,zero_add,← qm_cons,← pm_cons] using H 0
    · have h := H 1
      rw [tree,q_cons,p_cons]
      convert h using 1 <;> push_cast <;> ring

theorem tree_ord (f : Tariff) (l : Digits) :
    Packet f l (q l) (p l) (tree f l 1) := (tree_pair f l).2

theorem tree_min (f : Tariff) (l : Digits) :
    Packet f l (qm l) (pm l) (tree f l 0) := (tree_pair f l).1

theorem tree_plus (f : Tariff) (x : ℕ) (l : Digits) :
    Packet f ((x+1)::l) (q ((x+1)::l)) (p ((x+1)::l)) (tree f (x::l) 2) := by
  have h := ((tree_min f l).deeper (x+1)).seq
    ((((tree_ord f l).copies 2).deeper (x+1)).seq
      ((tree_ord f l).read x (Nat.le_succ x)))
  rw [tree,q_cons,p_cons]
  convert h using 1 <;> push_cast <;> ring

end VASS.Gen
