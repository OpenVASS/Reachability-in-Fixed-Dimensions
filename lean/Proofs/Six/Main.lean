import Proofs.Six.Weights

/-! Unconditional level-three hardness, including the sixth physical
counter and the frozen-counter requirement. -/

namespace VASS.Six

private def flip : Ports → Ports
  | .inr (.inr (.inl u)) => .inr (.inr (.inr (.inl u)))
  | .inr (.inr (.inr (.inl u))) => .inr (.inr (.inl u))
  | i => i

private theorem flip_inv (i : Ports) : flip (flip i) = i := by
  rcases i with (⟨⟩|⟨⟩|⟨⟩|⟨⟩|⟨⟩) <;> rfl

private def ports (i : Ports) : Unit ⊕ Ports := .inr (flip i)

private theorem ports_inj : Function.Injective ports :=
  fun _ _ h => (Function.LeftInverse.injective flip_inv) (Sum.inr.inj h)

private theorem frozen_iff (x : Vec (Unit ⊕ Ports)) :
    Frozen ports x ↔ (sixRead x).1 = 0 := by
  constructor
  · intro h
    exact h (.inl ()) (by simp [ports])
  · rintro h (⟨⟩|i) hi
    · exact h
    · exact (hi ⟨flip i,congrArg Sum.inr (flip_inv i)⟩).elim

private theorem out (x : Vec (Unit ⊕ Ports)) {p d c : ℕ}
    (h : (sixRead x).2 = (p,d,0,c,0)) : showPool ports x = (p,d,c,0,0) :=
  congrArg (fun y : Pool => (y.1,y.2.1,y.2.2.2.1,y.2.2.1,y.2.2.2.2)) h

private theorem init_load (n : ℕ) :
    (wt (uniform n) nilPool + 0,nilPool) = sixRead (zeros _) := by
  change (wt (uniform n) nilPool + 0,nilPool) = (0,nilPool)
  simp [wt,nilPool]

private theorem last_load (x : Pool) : wt (uniform 0) x = 0 := by
  simp [wt,uniform]

def height (a : ℕ) := a + 3*(a+1) + 2

theorem supplies {d : ℕ} (hd : 6 ≤ d) : Supplies 3 d := by
  apply supply_of_prefix (r := 2) _ ports_inj (by decide)
  · intro c
    let a (w : Word) := pad 3 c w.length
    have ha : Arithmetic (inputs 3) a := .var (.inr (.inr ⟨c,rfl⟩))
    have hh : Arithmetic (inputs 3) (fun w => height (a w)) :=
      (ha.add ((Arithmetic.const 3).mul (ha.add (.const 1)))).add (.const 2)
    obtain ⟨T,⟨g,hg,hg'⟩,hs,hf⟩ := track_generate hh
    refine ⟨g,hg,fun w => ⟨?_,?_⟩⟩
    · rintro _ ⟨x,hx,hz,rfl⟩
      have h := (hg' w).sound hx
      rw [← init_load (height (a w))] at h
      obtain ⟨e,he,_,h⟩ := hs w 0 nilPool _ h
      have hc := (frozen_iff x).mp hz
      rw [last_load,Nat.zero_add, hc] at he
      obtain ⟨p,D,u,hu,hle⟩ := generate_safe (h he.symm)
      rw [out x hu]
      refine ⟨?_,fun _ => rfl⟩
      simp only [bill,Pool.cap,Pool.free,tot2,Pool.count,Pool.debit,Nat.add_zero]
      rw [Nat.mul_right_comm]
      exact hle
    · let n := height (a w)
      have ht : 4 * F 3 (a w) ≤ tower n := tower_growth _
      refine ⟨tower n,show 2 * F 3 (a w) ≤ tower n by omega,fun m => ?_⟩
      let C := m + 3 + tower n
      have e := hf w 0 nilPool _ (generate_full n C (by unfold C;omega) (by unfold C;omega))
      rw [init_load,last_load,Nat.zero_add] at e
      obtain ⟨y,hy,hy'⟩ := (hg' w).full e
      refine ⟨C,by unfold C; omega,y,hy,(frozen_iff y).mpr (congrArg Prod.fst hy'),?_⟩
      rw [out y (show (sixRead y).2 = (tower n,4*tower n*C,0,C,0)
        from congrArg Prod.snd hy')]
      unfold bill
      congr 2
      ring
  · simpa [Ports] using hd

end VASS.Six

namespace VASS

theorem level_three {d : ℕ} (hd : 6 ≤ d) : Hard 3 d :=
  (Six.supplies hd).hard

end VASS
