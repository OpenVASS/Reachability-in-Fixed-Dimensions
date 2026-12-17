import Proofs.Generator.Initial
import Proofs.Ports
import Proofs.Generator.Matching

/-! The first ν restoring tests certify both register slots on any
exit which consumes the full allowance. -/

namespace VASS.Gen

open Action Pool

def certify (n : ℕ) : Action Pool :=
  keep ⊗ₐ ((fun x y => (J 0).rep 1 (swapQ x) (swapQ y)) ;;ₐ (J 0).rep (nu n-1))

theorem certify_code {X : Type} {V : (X → ℕ) → Prop} (n : ℕ) :
    Writes V poolRead (fun _ => certify n) :=
  idle.tensor ((swapQ_write ((J_write 0).copies (.const 1))).seq
    ((J_write 0).copies (.const (nu n-1))))

theorem split_bill (n z C : ℕ) :
    2*budget n z*C = bill (nu n+1) C z + bill (nu n-1) C 1 + bill 1 C 1 := by
  have he : nu n = (nu n-1)+1 := by have := nu_pos n;omega
  unfold budget bill
  linear_combination 2*C*he

theorem certify_sound {n : ℕ} {x y : Pool} (e : certify n x y)
    (hx : 2*budget n x.count*x.cap ≤ x.debit) :
    bill (nu n+1) y.cap y.count ≤ y.debit ∧
      (y.debit = bill (nu n+1) y.cap y.count → y.regs = (0,0)) := by
  obtain ⟨hz,z,h,g⟩ := e
  change x.count = y.count at hz
  obtain ⟨hm,hd,he⟩ := tests_sound h
  obtain ⟨hm',hd',he'⟩ := tests_sound g
  rw [mass_swap,mass_swap] at hm
  rw [mass_swap] at hd he
  change mass x.2 = mass z at hm
  change x.debit ≤ qD z + bill 1 (mass x.2) 1 at hd
  change x.debit = qD z + bill 1 (mass x.2) 1 → _ at he
  change qD z ≤ y.debit + bill (nu n-1) (mass z) 1 at hd'
  change qD z = y.debit + bill (nu n-1) (mass z) 1 → _ at he'
  have hc : x.cap = y.cap := hm.trans hm'
  rw [show mass x.2 = y.cap from hc] at hd he
  rw [show mass z = y.cap from hm'] at hd' he'
  rw [split_bill,hz,hc] at hx
  refine ⟨by omega,fun heq => ?_⟩
  obtain ⟨hv,hr⟩ := he (by omega)
  obtain ⟨hv',hr'⟩ := he' (by omega)
  have hw : qW z = 0 := (congrArg (fun x : Triple => x.2.1) hr).symm.trans (hv (by decide))
  have hv₀ := hv' (by unfold nu;omega)
  change y.2.2.2 = (0,0)
  rw [← hr']
  exact Prod.ext hv₀ hw

theorem certify_full (n z C : ℕ) :
    certify n (z,2*budget n z*C,C,0,0) (z,bill (nu n+1) C z,C,0,0) := by
  let d := bill (nu n+1) C z
  rw [split_bill]
  exact ⟨rfl,(d+bill (nu n-1) C 1,C,0,0),
    tests_full 1 _ (C,0,0) rfl,tests_full (nu n-1) d (C,0,0) rfl⟩

end VASS.Gen
