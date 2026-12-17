import Proofs.Upper.FixedDirection.Size

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t o e : List (Event d)} {f : Check d → List (Arc d)}
variable {S I : Finset (Fin d)} {i : Fin d} {H Q N T R W X : ℕ} {b y : Row d}


theorem meter_project {K A : ℕ} (h : Meter x (encode k s) R K A) :
    Meter x (bare s) R K A := by
  refine ⟨(encode_cost k s).trans h.price,?_⟩
  rw [← encode_effect k]
  exact h.error

end VASS.Ordinary.Travel.Layer

namespace VASS.Ordinary.Travel
open Bounds

theorem fixed_direction : FixedDirection := by
  obtain ⟨c,hc⟩ := action_access
  have he : Within Price.family (fun n => elementary c n) := ⟨c,fun _ => le_rfl⟩
  obtain ⟨j,hj⟩ := (he.add (.const 2)).pow (.const (2^8))
  refine ⟨j,?_⟩
  intro d G p q l z N X T Q H S I x b s W hN hl hv hn hm ha ht hh hx hb hs
  let K := elementary c (d+l+z)
  have hw : Layer.allowance K ≤ W := hj (d+l+z)
  let m := (marks s).length
  let M := Layer.expanded N
  let P := Layer.graph G m (Layer.checklist s)
  have h₁ : N ≤ M := Nat.le_of_succ_le (Layer.expands hN)
  obtain ⟨hp,hu,hv',hf,hg⟩ := Layer.checks G m N N l z (Layer.checklist s) hl hv hn
    (Layer.checklist_bound ha)
  have h₂ : P.length ≤ M := hp.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.mul_le_mul_right _ hm))
  have h₃ : BoundUpdates P M := fun a h i => (hu a h i).trans h₁
  obtain ⟨g,hd,htravel⟩ := hc P Layer.tag _ _ l z M X T (Q+N) H S I x b _
    (hN.trans h₁) h₂ h₃ hv' (Layer.room hN ht) ((Layer.enlarged_peak hN hw).trans hh)
    hx (fun i hi => (hb i hi).trans (Int.ofNat_le.mpr h₁)) hf (Layer.reference hs)
  have hk := Layer.slope_le hw
  have hd' : Direction G S I g K := ⟨hg _ hd.origin,hd.norm,hd.sign,hd.gain⟩
  refine ⟨g,hd'.mono hk,?_⟩
  intro R hr
  obtain ⟨v,hwalk,_,hmeter,hact⟩ := htravel _ hr
  obtain ⟨t,ht,hm,rfl,_⟩ := (Layer.check_routes _ _ _ _ hs.route).2 _ hwalk
  refine ⟨t,ht,hm,(Layer.meter_project hmeter).mono hk (Layer.enlarged_extra hN hw),?_⟩
  intro f h
  obtain ⟨hp,hr⟩ := Layer.tested_meets (f := f) (k := 0) (s := t)
    (hact _ (Layer.admissible h ha))
  exact ⟨hp,hr,fun hs => Layer.run_actions ht (hm.symm ▸ hs)⟩

end VASS.Ordinary.Travel
