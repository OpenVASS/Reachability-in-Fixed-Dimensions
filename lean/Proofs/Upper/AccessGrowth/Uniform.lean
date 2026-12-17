import Proofs.Upper.AccessGrowth.Iterate
import Proofs.Upper.Entrance.Induction

namespace VASS.Ordinary.Travel

variable {N W M h k e a b c d L V n m X Y l z : ℕ} {P : Limits}

open Bounds

namespace Growth

theorem envelope :
    ∃ c, ∀ d l z, Data d l z (elementary c (d+l+z)) := by
  obtain ⟨hd,hl,hz⟩ := data
  have hp : Within (elementaryFamily size) (fun p => shortPower p.1) :=
    ((hd.add (.const 3)).pow (hd.add (.const 1))).add (.const 1)
  have hh := (hd.add (.const 1)).mul (((Within.const 5).mul hd).add (.const 50))
  have he := ((((((Within.const 2).add hd).add hp).add hh).add
    (native hd hl hz)).add (budget hd hl hz)).add (slope_bound hd hl hz)
  obtain ⟨c,hc⟩ := he
  refine ⟨c,fun d l z => ?_⟩
  have h : 2+d+shortPower d+(d+1)*(5*d+50)+nativeSize d l z+listBudget d l z+
      routeSlope d l z ≤ elementary c (d+l+z) := hc (d,l,z)
  constructor <;> omega

end Growth

theorem access_growth : AccessGrowth := by
  obtain ⟨c,h⟩ := Growth.envelope
  have he : Within (elementaryFamily Growth.size)
      (fun p => elementary c (Growth.size p)) := ⟨c,fun _ => le_rfl⟩
  obtain ⟨k,hk⟩ := he.pow ((Within.const (2^40)).pow Growth.data.1)
  exact ⟨k,fun d l z => (Limits.bounded_levels (h d l z) d).mono (hk (d,l,z))⟩

theorem uniform_entrance : UniformEntrance := by
  obtain ⟨c,hc⟩ := access_growth
  refine ⟨c,?_⟩
  intro d G p q l z N X T S I x b w W hN hl hv hn ht hx hb h
  have hd : S.card ≤ d := (Finset.card_le_univ _).trans (Fintype.card_fin d).le
  have hg := hc d l z
  obtain ⟨g,hg'⟩ := small_entrance d l z G p q N X S I x b w hl hv hn hd hx hb
    (h.mono ((hg.2 N hN).2 X))
  exact ⟨g,hg'.mono h.inside ht hg.1 (hg.2 N hN).1⟩

end VASS.Ordinary.Travel
