import Statements.LevelRoute
import Proofs.Upper.SplitVisit.Theorem
import Proofs.Upper.Box.Weights
import Proofs.Upper.Normals.Integral
import Proofs.Upper.Axes.Budget

/-! A visit entrance is an actual prefix endpoint. Erase cycles from
the prefix control walk and keep the effect of its simple path as part
of the entrance representative. No optimization of the prefix is needed. -/

namespace VASS.Ordinary.Raw.Terminal

open Bounds Linear Linear.Ordered Linear.Grouping Chain

private theorem lift_effect_append {d : ℕ} (u v : List (Arc d)) :
    liftRow (effect (u ++ v)) = liftRow (effect u) + liftRow (effect v) := by
  funext i
  simp [effect_append, liftRow]

private theorem cycles_mem {d : ℕ} {G : List (Arc d)} {cs : List (List (Arc d))}
    (h : ∀ c ∈ cs, SimpleCycle G c) : liftRow (effect cs.flatten) ∈ cycleSpace G := by
  induction cs with
  | nil =>
    change liftRow (effect ([] : List (Arc d))) ∈ cycleSpace G
    rw [show liftRow (effect ([] : List (Arc d))) = 0 by funext i; simp [liftRow]]
    exact (cycleSpace G).zero_mem
  | cons c cs ih =>
    rw [List.flatten_cons, lift_effect_append]
    apply (cycleSpace G).add_mem
    · exact Submodule.subset_span ⟨c, h c List.mem_cons_self, rfl⟩
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

private theorem prefix_level {d E : ℕ} (A : Instance d) (H : Space d)
    (hH : cycleSpace A.graph ≤ H) {p : List (Arc d)} {y : Config d}
    (hp : Run A.graph A.source p y) (hE : (A.size + 1) * 2^A.size ≤ E) :
    Level H E y.stock := by
  obtain ⟨u, cs, hu, hs, hc, hperm⟩ := cycle_erasure _ _ _ _ hp.walk
  have hlength := (hu.length_le hs.of_append_left).trans A.count_le
  refine ⟨liftMark A.source.stock + liftRow (effect u), ?_, ?_⟩
  · intro i
    have hstock : |(A.source.stock i : ℝ)| ≤ ((2^A.size : ℕ) : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (A.endpoint_lt A.source_le i).le
    have heff : (effect u i).natAbs ≤ A.size * 2^A.size :=
      (effect_bound hu.subset i _ (fun a ha => (A.change_lt ha i).le)).trans
        (Nat.mul_le_mul_right _ hlength)
    have hsum : 2^A.size + A.size * 2^A.size ≤ E := by
      rw [Nat.add_mul, Nat.one_mul] at hE
      omega
    change |(A.source.stock i : ℝ) + (effect u i : ℝ)| ≤ (E : ℝ)
    exact (abs_add_le _ _).trans ((add_le_add hstock (lift_bound heff)).trans
      (by exact_mod_cast hsum))
  have hy (i : Fin d) :
      (y.stock i : ℝ) = (A.source.stock i : ℝ) + (effect p i : ℝ) := by
    exact_mod_cast hp.effect_eq i
  have he : liftMark y.stock - (liftMark A.source.stock + liftRow (effect u)) =
      liftRow (effect cs.flatten) := by
    funext i
    simp only [liftMark, liftRow, Pi.sub_apply, Pi.add_apply]
    rw [hy i, effect_perm hperm, effect_append, Int.cast_add]
    ring
  rw [he]
  exact hH (cycles_mem hc)

private theorem itinerary_levels {d L : ℕ} (A : Instance d) (H : Space d)
    (hH : cycleSpace A.graph ≤ H) {G : List (Arc d)} (hG : G ⊆ A.graph)
    {js : List (Journey d)} {bs w p : List (Arc d)} {x y : Config d}
    (h : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J)
    (hb : bs ⊆ G) (he : ∀ J ∈ js, J.graph ⊆ J.word)
    (hE : (A.size + 1) * 2^A.size ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hprefix : Run A.graph A.source p x) :
    ∃ s, Ready L s ∧ s.Represents G x y ∧ s.size = 2 * bs.length + 1 ∧ OnPlane H L s := by
  induction h generalizing p with
  | last J =>
    have hJ := hs J List.mem_cons_self
    obtain ⟨hr, hg⟩ := singleton hJ (he J List.mem_cons_self) hl hv
    exact ⟨_, hr, hg, rfl,
      (cycleSpace_mono (hJ.sub.trans hG)).trans hH, prefix_level A H hH hprefix hE⟩
  | @step J js bs a x w y hf h ih =>
    obtain ⟨ha, hb⟩ := List.cons_subset.mp hb
    have hJ := hs J List.mem_cons_self
    have hJ' := hJ.run.mono (hJ.sub.trans hG)
    have hp' := (hprefix.append hJ').append (Run.single (hG ha) hf)
    obtain ⟨s, hr, hg, hsize, hplane⟩ := ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hb
      (fun _ h => he _ (List.mem_cons_of_mem _ h)) hp'
    have h₁ := singleton hJ (he J List.mem_cons_self) hl hv
    have h₂ := jump hf ha hv
    obtain ⟨hr', hg'⟩ := compose (compose h₁ h₂) (s := _) (r := s) ⟨hr, hg⟩
    refine ⟨_, hr', hg', ?_, ⟨⟨(cycleSpace_mono (hJ.sub.trans hG)).trans hH,
      prefix_level A H hH hprefix hE⟩, trivial⟩, hplane⟩
    rw [size, size, size, size, hsize, List.length_cons]
    omega

private def initialLevelSize (s : ℕ) := (2*s+1) + (s+1)*2^s

private theorem initial_level_size : ∃ c, ∀ s, initialLevelSize s ≤ elementary c s := by
  have hs := elementary_start (id : ℕ → ℕ)
  exact (((Within.const 2).mul hs).add (.const 1)).add
    ((hs.add (.const 1)).mul ((Within.const 2).pow hs))

theorem level_route : LevelRoute := by
  obtain ⟨c, hc⟩ := initial_level_size
  refine ⟨c, ?_⟩
  intro d A H hH h
  obtain ⟨w, hw⟩ := h
  let L := elementary c A.size
  have hbase : initialLevelSize A.size ≤ L := hc A.size
  have hE : (A.size + 1) * 2^A.size ≤ L := (Nat.le_add_left ..).trans hbase
  have hcount : 2*A.size+1 ≤ L := (Nat.le_add_right ..).trans hbase
  have hsize : A.size ≤ L := by omega
  have hpow : 2^A.size ≤ L :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos A.size)).trans hE
  have hsub : w.dedup ⊆ w := fun a ha => List.mem_dedup.mp ha
  have hG : w.dedup ⊆ A.graph := hsub.trans hw.subset
  have hlen := clamp_length (List.nodup_dedup w) hG
  have hv : BoundUpdates w.dedup L := fun a ha i => (A.change_lt (hG ha) i).le.trans hpow
  have hw' := hw.restrict (H := w.dedup) (fun a ha => List.mem_dedup.mpr ha)
  obtain ⟨js, bs, route⟩ := component_split _ _ _ _ hw'
  obtain ⟨s, hr, hg, hn, hp⟩ := itinerary_levels A H hH hG route.itinerary route.slots
    route.bridges (route.local_words hsub) hE (hlen.trans (A.count_le.trans hsize)) hv (.nil _)
  have hb := (clamp_length route.distinct route.bridges).trans (hlen.trans A.count_le)
  have hg' := hg.enlarge hG
  refine ⟨s, ⟨by change 0 < L; omega, A.width_le.trans hsize, by omega, ?_, ?_, hr⟩, hg', hp⟩
  · rw [hg'.first]
    exact fun i => (A.endpoint_lt A.source_le i).le.trans hpow
  · rw [hg'.last]
    exact fun i => (A.endpoint_lt A.target_le i).le.trans hpow

end VASS.Ordinary.Raw.Terminal
