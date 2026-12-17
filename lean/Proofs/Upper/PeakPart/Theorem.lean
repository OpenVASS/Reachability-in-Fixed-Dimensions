import Proofs.Upper.PeakPart.Prefix

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d l z D S P R W T Q H K X r : ℕ} {G : List (Arc d)} {B : Part d}
    {m : Check d → Row d} {f : Check d → List (Arc d)} {s : List (Event d)}
    {a b : List (Check d)} {g : Row d} {i : Fin d}

namespace Part

theorem Items.total_cost (h : Items m f S Q T D (marks s)) (hs : Scale P R W S Q T)
    (hr : r ≤ S) (ht : (marks s).length ≤ S) (he : Meter g (bare s) (T*r) W (Q*S^3)) :
    (executeAt f s).length ≤ T*S^142 := by
  apply h.cost.trans
  apply le_trans _ (hs.charge (show 140 < 142 by decide) T)
  refine Nat.add_le_add ((he.price.trans (hs.price hr)).trans
    (Nat.mul_le_mul_left _ (hs.s_pow (by decide)))) ?_
  exact (Nat.mul_le_mul_right _ ht).trans (le_of_eq (by ring))

theorem Items.total_error (h : Items m f S Q T D (marks s)) (hs : Scale P R W S Q T)
    (ht : (marks s).length ≤ S) (he : Meter g (bare s) (T*r) W (Q*S^3)) (i : Fin d) :
    (effect (executeAt f s) i -
      (T : ℤ)*((r : ℤ)*g i + movement m (marks s) i)).natAbs ≤ Q*S^4 := by
  have h₁ := (h.meter i).trans (Nat.mul_le_mul_right Q ht)
  have h₂ := he.error i
  rw [mul_add,← mul_assoc,← Nat.cast_mul]
  have := hs.losses
  omega

theorem assemble (hs : Scale P R W S Q T) (hp : B.Prepared G l z S X H) (hr : r ≤ S)
    (ha : B.Actions G H S Q T D m f) (ht : Script B.graph B.start s B.finish)
    (hm : marks s = B.stops) (he : Meter g (bare s) (T*r) W (Q*S^3))
    (hu : Meets B.waiting B.activate B.old B.target (T*r) (executeAt f s)) :
    ∃ w, B.Realized G S Q T D W r g m w := by
  have hc (j) (hj : j ∈ marks s) : Walk G (B.project j.pc) (f j) (B.project j.pc) := by
    rw [hm] at hj
    obtain ⟨_,h,_⟩ := ha.play j hj
    exact h.paid.trace
  obtain ⟨w,hw,hc⟩ := project_script hp.project ht hc
  have hv : Items m f S Q T D (marks s) := hm.symm ▸ ha.items
  have hl := (congrArg List.length hm).le.trans hp.times
  refine ⟨w,hw,?_,?_,fun i => ?_,fun u v e i b hb => ?_,s,ht,hm,fun i => ?_⟩
  · refine ⟨changes_legal hc.symm hu.legal,fun i hi => ?_,fun i hi => ?_⟩
    · rw [changes_effect hc];exact hu.small i hi
    · rw [changes_effect hc];exact hu.large i hi
  · rw [changes_length hc];exact hv.total_cost hs hr hl he
  · rw [changes_effect hc,gain,← hm];exact hv.total_error hs hl he i
  · obtain ⟨a,b',e',h'⟩ := changes_cut hc e
    rw [changes_effect h']
    rw [← hm] at hb
    apply (hv.control i b hb a b' e').trans
    apply add_le_add le_rfl
    apply Int.ofNat_le.mpr
    have := Nat.mul_le_mul_right Q hl
    have := he.price
    have := hs.losses
    omega
  · rw [changes_effect hc];exact hv.residue _

end Part

theorem peak_rule : PeakRule := by
  obtain ⟨c,hc⟩ := fixed_direction
  refine ⟨c,?_⟩
  intro d G B l z S X H P R W T Q hs hk hp hh
  let N := allowance S+1
  have hn : 2 ≤ N := (hs.positive.trans hs.allows).trans (Nat.le_succ _)
  have hn' := Nat.le_succ (allowance S)
  obtain ⟨g,hg,h⟩ := hc B.graph B.start B.finish l z N X (T*S) (S*Q) H
    B.waiting B.activate B.old B.target B.script hn (hp.count.trans hn')
    (fun a e i => (hp.updates a e i).trans hn') hp.native
    (hp.times.trans (hs.allows.trans hn')) (fun j hj i => (hp.checks j hj i).trans hn')
    hs.input ((peak_mono hn hk).trans hh) hp.entry
    (fun i hi => (hp.exit i hi).trans (Int.ofNat_le.mpr hn')) hp.ref
  refine ⟨g,hg.mono hk,?_⟩
  intro r hr D m f ha
  obtain ⟨t,ht,hm,he,hu⟩ := h (T*r) (Nat.mul_le_mul_left _ hr)
  exact Part.assemble hs hp hr ha ht hm (he.mono hk (hs.small_travel hk))
    (hu f (ha.admits hp.times)).2.1

end VASS.Ordinary.Raw.Terminal
