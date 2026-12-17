import Proofs.Upper.TapeCode.Panel

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q n b t r L H M N K T W : ℕ} {G E w u : List (Arc d)}
    {x y : Config d} {π : Price d} {i j k l : Fin d} {σ : ℤ} {C : Chart d}
    {A : Tape d} {F : Frame} {m : ℕ → ℕ} {v : Key → ℕ}
    {X Y : Stocking d} {P : Packet}

theorem adjust_size {f : Key → ℕ} (hf : ∀ z, f z ≤ 1) (hb : b ≤ N) (hp : p ≤ N) :
    (adjust f b p).Small N := by
  refine ⟨by simpa [adjust] using hb,fun z => ?_⟩
  simpa [adjust] using (Nat.mul_le_mul hp (hf z))

theorem const_size {a : ℕ} (ha : a ≤ N) : (constant a).Small N :=
  ⟨by simpa [constant] using ha,fun _ => Nat.zero_le _⟩

theorem guard_size (hf : F.Small n (fixedSize n L p q))
    (hn : ∀ z, Limited n 1 (F.column z)) (hs : sizeLimit n L p q ≤ N)
    (G : List (Arc d)) (π : Price d) (i j : Fin d) (x : Config d) (l : Fin d) :
    let g := guards G π i j p q n L x F l
    g.1.Small N ∧ g.2.Small N := by
  have hf' := hf.1
  unfold sizeLimit at hs
  dsimp only [guards]
  split
  · refine ⟨adjust_size ?_ (by omega) (by omega),const_size (Nat.zero_le _)⟩
    intro z
    exact (Nat.le_add_right ..).trans (hn z).1
  split
  · refine ⟨adjust_size ?_ (by omega) (by omega),const_size (Nat.zero_le _)⟩
    intro z
    exact (Nat.le_add_left ..).trans (hn z).1
  split
  · have he : (cushion n L p q).Small N := by
      simp only [cushion,Affine.Small,Int.natAbs_natCast]
      exact ⟨by omega,fun _ => by omega⟩
    exact ⟨he,he⟩
  exact ⟨const_size ((min_le_left ..).trans (by omega)),const_size (Nat.zero_le _)⟩

theorem panel_size (h : A.Valid G π i j p q L x y)
    (hf : F.Small A.length (fixedSize A.length L p q))
    (hn : ∀ z, Limited A.length 1 (F.column z)) (hs : sizeLimit A.length L p q ≤ N) :
    (A.panel G π i j p q L x F).Small N := by
  intro l
  refine ⟨⟨?_,?_⟩,guard_size hf hn hs G π i j x l⟩
  · refine (anchor_bound h hf le_rfl l).trans ?_
    unfold sizeLimit keep at hs
    omega
  · intro z
    have he := score_bound (g := fun b => A.step b l)
      (fun b hb => h.increment b hb l) (hn z).2 le_rfl
    refine he.trans ?_
    rw [one_mul]
    unfold sizeLimit keep extent at hs
    omega

end VASS.Ordinary.Raw.Reward.Layers.Tape
