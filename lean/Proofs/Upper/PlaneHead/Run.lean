import Proofs.Upper.PlaneHead.Step

/-! The initial weight accounts for all top visits. Apply the same
two-rank induction at width independent of the initial rank cap,
including the first pair at ranks four and five. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Budget Linear Linear.Ordered Linear.Grouping Pair

theorem run (a b g : ℕ) :
    ∃ c, ∀ {d r k t L f v : ℕ} {s : Chain d} {e : Entry} {u : Tree d (Job d)},
      2 ≤ k → Paced r k a f v → NestedCarry r k t f v →
      0 < L → d ≤ L → Bounded L s.first → Bounded L s.last →
      L ≤ e.cap → e.cap = elementary g L → e.Fits e.cap →
      Tree.LiftAt Job.visit (Good true r b (PendingOffer r b e) e e.cap) r e.cap s u →
      (u.body Job.visit).size ≤ e.cap →
      s.Closed (cutoff (k+1) c (max L t)) := by
  obtain ⟨z,hz⟩ := opening_bound g
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨p,hp⟩ := (f.elementary z).add f
  obtain ⟨q,hq⟩ := Plane.step a b
  obtain ⟨c,hc⟩ := indexed_descent p q
  refine ⟨c,?_⟩
  intro d r k t L f v s e u hk scan lower pos dim first last hl eq fit hu hs
  let P := PendingOffer (d := d) r b e
  let n := opening d e.cap + t
  let X := e.cap + t
  have hm : e.cap ≤ X := Nat.le_add_right ..
  have hn : X ≤ n := Nat.add_le_add_right (Nat.le_add_right ..) t
  have hn' : n ≤ elementary p (max L t) := by
    have bound : opening d e.cap ≤ elementary z L := by rw [eq]; exact hz d L dim
    exact (Nat.add_le_add (bound.trans (elementary_mono z (le_max_left L t)))
      (le_max_right L t)).trans (hp (max L t))
  have hw := Tree.weight_le (t := u) (fun i _ => fee_le e i hm)
  have w : u.weight (fee e X) ≤ n :=
    hw.trans ((initial_weight u e hs rfl).trans (Nat.le_add_right ..))
  have initial : Live true r b t L P s e X (u.weight (fee e X)) :=
    ⟨hl.trans hm,Nat.le_add_left ..,fit.mono hm,u,
      ⟨hu.valid.mono hm,hu.first,hu.last,hu.project,fun i hi => (hu.good i hi).mono hm⟩,
      hs.trans hm,rfl⟩
  have en := hm.trans hn
  obtain ⟨K,hK,hans⟩ := hc k _ n (fun K => s.Closed K) (Live true r b t L P s e) hk hn'
    ⟨X,hn,_,w,initial⟩
    (fun _ _ => hq hk scan lower pos dim first last (dim.trans (hl.trans en)) en)
  exact Chain.Exec.weaken hans hK

theorem at_cap (a : ℕ) :
    ∃ c, ∀ {r k t f b : ℕ}, 2 ≤ k →
      Paced r k a f b → NestedCarry r k t f b →
      ∀ {d L : ℕ} {s : Chain d} {H : Space d}, dimension H = r+2 →
        (∃ z ∈ H, Available Finset.univ z) → s.Problem L → OnPlane H L s →
        s.Closed (cutoff (k+1) c (max L t)) := by
  obtain ⟨u,g,hg⟩ := Plane.top_label
  obtain ⟨c,hc⟩ := run a u g
  refine ⟨c,?_⟩
  intro r k t f b hk scan lower d L s H hd pos hs hp
  obtain ⟨e,eq,hl,fit,u,hu,sz⟩ := hg hd pos hs hp
  exact hc hk scan lower hs.positive hs.dim hs.first hs.last hl eq fit hu sz

theorem closure (batches : Batches) : PlaneClosure := by
  obtain ⟨b,hb⟩ := carry_base
  obtain ⟨f,a,l,base,top,scans⟩ := batches b
  obtain ⟨u,hu⟩ := carry_next l
  obtain ⟨v,hv⟩ := carry_next a
  obtain ⟨c,hc⟩ := at_cap a
  obtain ⟨z,hz⟩ := at_cap l
  refine ⟨max c z,u+v,?_⟩
  intro m hm d L s H hd pos hs hp
  by_cases eq : m = 2
  · subst m
    exact resize (le_max_right ..) (le_refl (u+v))
      (hz le_rfl top (carry_start hb) hd pos hs hp)
  have ge : 3 ≤ m := by omega
  have carry : ∀ i, 3 ≤ i → NestedCarry (2*i) i (u+v) f b := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact hu (Nat.le_add_right ..) le_rfl base (carry_start hb)
    | succ i hi ih =>
      rw [Nat.mul_succ]
      exact hv (Nat.le_add_left ..) (by omega : 2 ≤ i) (scans i hi).1 ih
  exact resize (le_max_left ..) le_rfl (hc hm (scans m ge).2 (carry m ge) hd pos hs hp)

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
