import Proofs.Upper.TimedSites.Order

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}

namespace Timed

variable {f : Fin n → List (Site d)}

structure Placed (G : List (Arc d)) (W : Finset (Fin d)) (L : ℕ)
    (x : Config d) (w : List (Arc d)) (Y : Site d) : Prop where
  ready : Y.Ready L
  sub : Y.graph ⊆ G
  test : Y.test = W ∧ Y.guard = W
  cut : ∃ z, Run G x w z ∧ Y.pc = z.pc ∧ Y.old = marking z

theorem Placed.shift (h : Placed G W L x (a::w) Y) (ha : a ∈ G) (hf : a.Fires x y) :
    Placed G W L y w Y := by
  obtain ⟨z,hz,hpc,hx⟩ := h.cut
  exact ⟨h.ready,h.sub,h.test,z,Run.cut_unique (u := [a]) hz (.single ha hf),hpc,hx⟩

theorem at_edge (ht : ∀ Y ∈ us, Placed G W L x [a] Y) (ha : a ∈ G) (hf : a.Fires x y)
    (hr : Dated G W L y w z t) : Dated G W L y w z (us ++ t) := by
  induction us with
  | nil => exact hr
  | cons Y us ih =>
    have hy := ht Y List.mem_cons_self
    obtain ⟨b,hb,hpc,hx⟩ := hy.cut
    obtain rfl := hb.unique (.single ha hf)
    exact .stop hy.ready hy.sub hy.test hpc hx (ih fun _ hm => ht _ (List.mem_cons_of_mem _ hm))

theorem dates (hw : Run G x w y) (g : Fin w.length → List (Site d))
    (ht : ∀ k, ∀ Y ∈ g k, Placed G W L x (w.take (k.val+1)) Y) :
    Dated G W L x w y (gather g) := by
  induction hw with
  | nil => simp [gather];exact .nil _
  | @cons x y z a w ha hf hw ih =>
    change Dated G W L x (a::w) z (gather (n := w.length+1) g)
    rw [cons]
    refine .edge ha hf (at_edge (fun Y hy => ht 0 Y hy) ha hf ?_)
    apply ih
    intro j Y hy
    exact (ht j.succ _ hy).shift ha hf

theorem ready (h : Return G W W (marking x) x.pc w) (hl : G.length ≤ L)
    (hv : BoundUpdates G L) (a : ℝ) (ha : 0 ≤ a) :
    (Site.mk G W x.pc (marking x) (a • liftRow (effect w)) W).Ready L :=
  ⟨hl,hv,fun _ _ => Int.natCast_nonneg _,.inl ⟨rfl,(Conic.single (P := OptionAt G W x.pc (marking x))
    ⟨w,h,rfl⟩).scale ha⟩⟩

end Timed
end VASS.Ordinary.Raw.Terminal
