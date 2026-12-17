import Proofs.Upper.StoredLabels.Cuts

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B U M p q n : ℕ} {G H w u v r c t : List (Arc d)} {x y z : Config d}
    {W F : Finset (Fin d)} {cs : List (List (Arc d))} {f : ℕ → ℕ}

open CutStock Placement

theorem stored_labels : StoredLabels := by
  intro d G W F x y w cs M V L r B hw h hl hg hf hr hb D
  let fs := units F
  let f := MultiStore.control B fs
  let H := MultiStore.graph G B fs
  obtain ⟨z,hz⟩ := state hw r
  obtain ⟨hi,t,ht,he⟩ := (MultiStore.correct G B fs x z (w.take r)).mp
    ⟨hz,boxes (fun _ _ => rfl) hb⟩
  change t.map (Travel.relabel f) = w.take r at he
  have hlen : t.length = r := by
    simpa only [List.length_map,List.length_take,min_eq_left hr] using congrArg List.length he
  have hD : H.length ≤ D :=
    (MultiStore.length_bound ..).trans
      (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive B) (units_length F)))
  have hp : ∀ a ∈ H, Travel.relabel f a ∈ G := fun _ e => MultiStore.edge e
  choose s hs using fun k : Fin w.length => state ht (k.val+1)
  have hm (k : Fin w.length) (hk : k.val < r) :
      (t.take (k.val+1)).map (Travel.relabel f) = w.take (k.val+1) := by
    rw [List.map_take,he,List.take_take,min_eq_left hk]
  have ha (k : Fin w.length) (hk : k.val < r) :
      Run G x (w.take (k.val+1)) (project f (s k)) := by
    have hx : project f (MultiStore.lift B x fs) = x := by
      unfold project
      rw [show f (MultiStore.lift B x fs).pc = x.pc from control_lift hi,MultiStore.stock_lift]
    have h' := projectRun (hs k) hp
    rwa [hm k hk,hx] at h'
  obtain ⟨τ,hτ⟩ := labels H hD s hs
  refine ⟨τ,fun u v huv hv e => ⟨_,ha v hv,?_⟩⟩
  intro k huk hkv
  have hk := Nat.lt_of_le_of_lt hkv hv
  obtain ⟨b,hr',he'⟩ := h.stored k hf (hs k).walk (hm k hk) (ha k hk)
  obtain ⟨_,hu⟩ := segment (hs u) (hs k) (Nat.succ_le_succ (Fin.le_of_lt huk))
  obtain ⟨_,hv'⟩ := segment (hs k) (hs v) (Nat.succ_le_succ hkv)
  have ht' := StoredVisit.commit hu hv' (hτ u v huv (hv.trans_le hlen.ge) e)
    hr' hf hD hp (fun _ _ h' => restores_units (List.Subset.refl _) h') hg
  rw [he'] at ht'
  exact ht'

end VASS.Ordinary.Raw.Terminal
