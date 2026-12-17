import Proofs.Upper.PhysicalRetention.Charges

/-! Read the motion and fee identities on the same chronological plan.
A single price estimate pays for the request and for the untested rows. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L H M : ℕ} {G : List (Arc d)} {A : Chunk d}
  {T R J : Finset (Fin d)} {x y z : Stock d} {p q r : List (Stock d)}
  {I : Letter d P} {C : Visit d P} {cs ds : List (Visit d P)}
  {S : Positions d n P} {N : Type} [Fintype N]
  {e : N → Timeline.Step n T (Fee d P)} {μ : N → ℝ} {f : Fin n → Stock d}

theorem physical_plan (hs : S.Valid) (hg : BoundUpdates S.graph L)
    (hp : Ledger.Paid T x (List.ofFn S.old)) (hy : ∀ i ∈ T, 0 ≤ y i)
    (he : ∀ i ∈ T, y i ≤ (x+(List.ofFn S.old).sum) i)
    (hh : 1 ≤ H) (hk : 10*H ≤ K)
    (hc : (S.job T x y).Positive (rateBound d P L) H) :
    ∃ f : Fin n → Stock d, (∀ t, S.offers t (f t)) ∧
      Budget S.letter (List.ofFn S.old) (List.ofFn f) ∧
      MeetsRequest T K x y (List.ofFn f) ∧
      16 * travel Finset.univ (List.ofFn f) ≤ K * mass T y := by
  have hb : ∀ z, (S.job T x y).legal z → z.Bounded (rateBound d P L) :=
    fun _ ho => Positions.bounded hg ho
  have hb' : (1:ℝ) ≤ rateBound d P L := by exact_mod_cast rateBound_pos d P L
  obtain ⟨N,fi,e,μ,hm,hd,hl,ha⟩ := retention_cost _ _ _ hb' (by exact_mod_cast hh)
    (hs.consistent hy) hb (hs.solvable hp he) hc
  obtain ⟨f,hf,hr⟩ := collect hm
  have h : size (S.job T x y).request = mass T y := (mass_subtype T y).symm
  rw [h] at hl
  have hcost : rateBound d P L * Timeline.cost e μ n ≤ K * mass T y :=
    hl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mass_nonneg hy))
  refine ⟨f,fun t => (hf t).1,budget_iff.mpr ?_,⟨hr.paid hm hy,?_,?_,?_⟩,
    (hr.physical (fun k => hb _ (hm.legal k)) hm.nonneg).trans hcost⟩
  · rw [hr.usage_eq]
    exact hm.fees
  · intro i hi
    have hu := hm.paid n le_rfl (⟨i,hi⟩ : T)
    rw [← hr.exit,Job.need,if_pos rfl] at hu
    exact hu
  · rw [hr.travel_eq]
    exact hd.trans hcost
  intro u hu
  have hn : u.length ≤ n := by simpa using hu.length_le
  have ha' := ha u.length hn
  rw [← hr.at_mass,show size (S.job T x y).start = mass T x from (mass_subtype T x).symm] at ha'
  obtain ⟨v,hv⟩ := hu
  rw [← hv,List.take_left] at ha'
  exact ha'.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 6*H ≤ K by omega)) (mass_nonneg (hr.paid hm hy u ⟨v,hv⟩)))

end VASS.Ordinary.Raw.Terminal.Retain
