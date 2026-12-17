import Proofs.Generator.Digits
import Proofs.Generator.PayFull

namespace VASS.Gen.Higher

open Action

def op (κ n : ℕ) (l : Digits) :=
  start l ;;ₐ charge (payments κ n) l

theorem op_code (κ n : ℕ) : LCode (op κ n) :=
  start_code.seq (LCode.charge (payments_code _ _))

/-- The immediate predecessor digit is inaccessible during payment.
Afterwards it receives κ tokens and one per argument token transferred. -/
def increasePrev (κ n : ℕ) : Cmd := fun t x y =>
  ∃ i j l v, x.2.1 = i::l ∧ y.2.1 = j::l ∧
    op κ n (l ++ [t]) (x.1,x.2.2) (v,y.2.2) ∧ increase κ (i,v) (j,y.1)

theorem increasePrev_code (κ n m : ℕ) : CCode (m+1) (increasePrev κ n) := by
  intro X V top ht
  apply ((((op_code κ n m).under).seq (increase_code κ m)) ht).mono
  intro D _ hw
  apply hw.congr
  intro k x y
  constructor
  · rintro ⟨z,⟨a,u,v,ha,rfl,rfl,hl,he⟩,i,j,l,hi,hj,hb,h⟩
    obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp ha
    change r::v.2.1 = i::l at hi
    obtain ⟨rfl,rfl⟩ := List.cons.inj hi
    change v.2.2 = y.2.2 at hb
    refine ⟨r,j,u.2.1,v.1,rfl,?_,?_,h⟩
    · rw [hl];exact hj
    · rw [← hb];exact he
  · rintro ⟨i,j,l,v,hx,hy,e,h⟩
    exact ⟨(v,i::l,y.2.2),
      ⟨[i],(x.1,l,x.2.2),(v,l,y.2.2),rfl,Prod.ext rfl (Prod.ext hx rfl),rfl,rfl,e⟩,
      i,j,l,rfl,hy,rfl,h⟩

namespace Context

variable (c : Context)

theorem op_sound {u v : Triple} {a b : Bank} (e : op c.κ c.n c.s (u,a) (v,b))
    (hz : argument u = c.z) (ha : a.OK) :
    u.1 = v.1 ∧ argument v = c.z ∧ b.OK ∧ b.scale ≤ a.scale ∧
      (Prices.flat c.π₀).slack a ≤ (Prices.flat c.V).slack b := by
  obtain ⟨⟨w,d⟩,⟨⟨hh,h⟩,g⟩,he,hp⟩ := e
  change w = v at he
  subst w
  obtain ⟨k,hk⟩ := star_iff.mp h
  obtain ⟨h₁,h₂⟩ := (forward_rep ..).mp hk
  have hv : argument v = c.z := by simp only [argument] at *;omega
  have hr : v.2.2 ≤ c.z := by unfold argument at hv;omega
  obtain ⟨hb,hle,he⟩ := ((gather_safe c.π₀).seq (c.payments_safe hr)).run ⟨d,g,hp⟩ ha
  exact ⟨hh,hv,hb,hle,he⟩

theorem op_full {a : Bank} (ha : Tight (blank (c.n+1) ++ c.old) 0 c.z a) :
    ∃ b : Bank, Realize (op c.κ c.n c.s) ((0,c.z,0),a) ((0,0,c.z),b) ∧
      Tight (blank c.n ++ (c.z+c.κ)::c.s) 0 0 b := by
  obtain ⟨e,he⟩ := start_full ha
  unfold Tight at he
  rw [c.old_price] at he
  obtain ⟨b,g,hb,hp⟩ := c.payments_full he.1 ha.2 rfl rfl
  refine ⟨b,Realize.seq (P := start c.s) e (Realize.step (u := Eq) rfl g),?_,hp.pos⟩
  rw [c.new_price]
  exact hb

end Context
end VASS.Gen.Higher
