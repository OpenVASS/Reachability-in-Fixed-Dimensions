import Proofs.Upper.PlanarScan.Range

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

namespace Scales

def Part (G : List (Arc d)) (J : Finset (Fin d)) (A : Chunk d) (E M h : ℕ) :=
  ∃ t, Licensed G A M h t ∧ MovementPlan.Charges J E M ⟨A,t⟩

theorem Part.relax (h₀ : Part G J A E M h) (he : E ≤ N) (hm : M ≤ B) (ht : s ≤ h) :
    Part G J A N B s := by
  obtain ⟨t,hl,hc⟩ := h₀
  have hn : (E : ℝ) ≤ N := by exact_mod_cast he
  exact ⟨t,hl.relax hm ht,hc.count.trans hm,
    fun i hi u v e => (neg_le_neg hn).trans (hc.paid i hi u v e),
    fun i => (hc.finish i).trans hn⟩

theorem shrinks (G : List (Arc d)) (J : Finset (Fin d)) (A : Chunk d) (E : ℕ)
    (hc : Monotone C) (hr : Monotone R) :
    Shrinks (fun x y => Part G J A E (C x) (R y)) :=
  fun hl hh hp => hp.relax le_rfl (hc hl) (hr hh)

theorem side (hs : Sweep G s h U W x w y cs) (ht : ∀ A ∈ cs, Part G J A E M B) :
    ∃ m, LicensedSide G J x y cs M M (d*(U+E)) B m := by
  choose! f hf using ht
  let make (C : Chunk d) : MovementPlan d := ⟨C,f C⟩
  have he : (cs.map make).map MovementPlan.part = cs := by
    rw [List.map_map];exact List.map_id _
  have hp (Z) (hz : Z ∈ cs.map make) :
      Licensed G Z.part M B Z.sites ∧ MovementPlan.Charges J E M Z := by
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hz
    exact hf _ hC
  obtain ⟨hn,ht,hc⟩ := MovementPlan.totals hs he (fun _ hz => (hp _ hz).2)
  refine ⟨_,he,fun _ hz => (hp _ hz).1,hn,?_,ht,hc⟩
  intro Y hy
  obtain ⟨Z,hz,hm⟩ := List.mem_flatMap.mp hy
  exact ((hp _ hz).1.sites Y hm).1

def Ready (G : List (Arc d)) (J : Finset (Fin d)) (cs : List (Chunk d))
    (E : ℕ) (C R : ℕ → ℕ) (x y : ℕ) :=
  ∀ A ∈ cs, Part G J A E (C x) (R y)

theorem reduce (G : List (Arc d)) (J : Finset (Fin d)) (cs : List (Chunk d)) (E : ℕ)
    (hc : Monotone C) (hr : Monotone R) : Shrinks (Ready G J cs E C R) :=
  fun hl hh hp A he => shrinks G J A E hc hr hl hh (hp A he)

theorem request (hs : Sweep G s h U W x w y cs) (hc : Monotone C) (hr : Monotone R)
    (ht : ∀ A ∈ cs, Request d p q K (fun x y => Part G J A E (C x) (R y))) :
    Request d p q (d*K) (Ready G J cs E C R) := by
  have hn := hs.length.trans (show W.card ≤ d by simpa using Finset.card_le_univ W)
  exact (series cs (fun A x y => Part G J A E (C x) (R y))
    (fun A _ => shrinks G J A E hc hr) ht).map
    (Nat.mul_le_mul_right K hn) (fun _ _ h => h)

end Scales
end VASS.Ordinary.Raw.Terminal
