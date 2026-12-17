import Proofs.Six.Tower

/-!
Each complete step checks p,t twice, d and x twice, and s once with
weight two. Thus a suffix of n further steps contributes the same weight
2n to all five coordinates. This avoids any variable permutation in the
printer.
-/

namespace VASS.Six

variable {X : Type} {V : (X → ℕ) → Prop}

def uniform (n : ℕ) : Pool := (2*n,2*n,2*n,2*n,2*n)

theorem small5 {a b c d e : X → ℕ}
    (ha : Arithmetic V a) (hb : Arithmetic V b) (hc : Arithmetic V c)
    (hd : Arithmetic V d) (he : Arithmetic V e) :
    Small V (fun x => (a x,b x,c x,d x,e x)) := by
  rintro (⟨⟩|⟨⟩|⟨⟩|⟨⟩|⟨⟩) <;> assumption

theorem small_uniform {n : X → ℕ} (h : Arithmetic V n) : Small V (fun x => uniform (n x)) := by
  have a := (Arithmetic.const 2).mul h
  exact small5 a a a a a

theorem track_step {n : X → ℕ} (h : Arithmetic V n) :
    Track V (fun x => uniform (n x + 1)) (fun x => uniform (n x)) (fun _ => step) := by
  have a := (Arithmetic.const 2).mul h
  have b := a.add (.const 1)
  have c := a.add (.const 2)
  have r₀ := track (small_uniform (h.add (.const 1))) rounds_write
  have r₁ := track (small5 b c c c b) cancel_write
  have r₂ := track (small5 b b c c b) save_write
  have r₃ := track (small5 b b c b b) boost_write
  have r₄ := track (small5 b a a b b) moveP_write
  have r₅ := track (small5 a a a b b) moveX_write
  have r₆ := track (small5 a a a a b) moveT_write
  refine r₀.seq (Track.seq (cut (p := fun s => s.1 = 0 ∧ s.2.2.2.2 = 0) ?_ ?_)
    (r₁.seq (Track.seq (cut (p := fun s => s.2.1 = 0) ?_ ?_)
    (r₂.seq (Track.seq (cut (p := fun s => s.2.2.2.1 = 0) ?_ ?_)
    (r₃.seq (Track.seq (cut (p := fun s => s.2.2.1 = 0 ∧ s.2.1 = 0) ?_ ?_)
    (r₄.seq (Track.seq (cut (p := fun s => s.1 = 0) ?_ ?_)
    (r₅.seq (Track.seq (cut (p := fun s => s.2.2.2.1 = 0) ?_ ?_)
    (r₆.seq (cut (p := fun s => s.2.2.2.2 = 0) ?_ ?_)))))))))))))
  all_goals
    intro x s
    simp only [uniform,wt,Nat.mul_succ,Nat.add_mul,Nat.one_mul]
    omega

theorem track_repeat {n : X → ℕ} (h : Arithmetic V n) :
    Track V (fun x => uniform (n x)) (fun _ => uniform 0) (fun x => step.rep (n x)) := by
  obtain ⟨T,hw,hs,hf⟩ := track_step (Arithmetic.index (V := V))
  refine ⟨_,hw.down h,?_,?_⟩
  · intro x e a y
    dsimp only
    induction n x generalizing a e with
    | zero =>
      rintro rfl
      exact ⟨e,rfl,le_rfl,fun _ => rfl⟩
    | succ i ih =>
      rintro ⟨⟨d,b⟩,he,hb⟩
      obtain ⟨f,hd,hle,hstep⟩ := hs (x,i) _ _ _ he
      change d = wt (uniform i) b + f at hd
      subst d
      obtain ⟨g,hg,hg',hg''⟩ := ih f b hb
      exact ⟨g,hg,by omega,fun heq => ⟨b,hstep (by omega),hg'' (by omega)⟩⟩
  · intro x e a b
    dsimp only
    induction n x generalizing a with
    | zero =>
      intro e
      change a = b at e
      subst a; rfl
    | succ i ih =>
      rintro ⟨y,h₁,h₂⟩
      exact ⟨_,hf (x,i) e a y h₁,ih y h₂⟩

theorem track_generate {n : X → ℕ} (h : Arithmetic V n) :
    Track V (fun x => uniform (n x)) (fun _ => uniform 0) (fun x => generate (n x)) :=
  (track (small_uniform h) seed_write).seq (track_repeat h)

end VASS.Six
