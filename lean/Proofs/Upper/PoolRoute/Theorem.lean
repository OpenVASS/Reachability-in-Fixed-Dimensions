import Proofs.Upper.PoolRoute.Route
import Proofs.Upper.Return.Guard

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B E M U N : ℕ} {G H w u v : List (Arc d)}
    {W F : Finset (Fin d)} {J : Journey d} {x y z : Config d} {i : Fin d}
    {f : ℕ → ℕ} {a : Arc d} {t s : List (Site d)} {Y : Site d}

open Placement

theorem pool_route : PoolRoute := by
  intro d G W F x y w L B U hl hv hr hf hb hu
  let fs := units F
  let f := MultiStore.control B fs
  let D := storedSize d L B
  let M := routeCap d L B
  obtain ⟨hi,u,hw,he⟩ := (MultiStore.correct G B fs x y w).mp
    ⟨hr,boxes (fun _ _ => rfl) hb⟩
  change u.map (Travel.relabel f) = w at he
  have hs : Below W (marking (MultiStore.lift B x fs)) u U := by
    intro r s h i h'
    have h₁ := hu (r.map (Travel.relabel f)) (s.map (Travel.relabel f))
      (by rw [← he,h,List.map_append]) i h'
    rw [effect_relabel] at h₁
    rwa [marking,MultiStore.stock_lift]
  let H := u.dedup
  have h₁ : H ⊆ u := fun _ e => List.mem_dedup.mp e
  have h₂ : u ⊆ H := fun _ e => List.mem_dedup.mpr e
  have hg := h₁.trans hw.walk.subset
  have hD : H.length ≤ D :=
    (clamp_length (List.nodup_dedup _) hg).trans
      ((MultiStore.length_bound ..).trans
        (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive B) (units_length F))))
  obtain ⟨js,bs,hc⟩ := component_split _ _ _ _ (hw.restrict h₂)
  have hj : ∀ J ∈ js, StoredVisit G F f J D := by
    intro J h
    have hJ := hc.slots J h
    have ha := hJ.sub.trans hg
    exact ⟨hJ.run,hc.local_words h₁ J h,hJ.strong,hJ.length_le.trans hD,
      fun _ e => MultiStore.edge (ha e),fun _ _ h' => restores_units ha h'⟩
  have hm : L ≤ M := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨t,ht,hn,hm'⟩ := route hc.itinerary hj (fun _ h => MultiStore.edge (hg (hc.bridges h)))
    hf hl hv hm (Nat.le_add_left ..) hs
  have hx : project f (MultiStore.lift B x fs) = x := by
    unfold project
    rw [show f (MultiStore.lift B x fs).pc = x.pc from control_lift hi,MultiStore.stock_lift]
  rw [hx,he] at ht
  rw [he] at hm'
  have hn' := hc.count.trans (Nat.succ_le_succ hD)
  rw [ht.run.unique hr] at ht
  exact ⟨t,ht,hn.le.trans hn',hm'.enlarge (Nat.mul_le_mul_right _ hn')⟩

end VASS.Ordinary.Raw.Terminal
