import Proofs.Upper.EvenMachine.Paths

/-! The table has one row per cut, including the initial cut
even for a run of length zero. The stock bound is strict, so
every row fits at base (N+1)b. -/

namespace VASS.Ordinary.EvenMachine

variable {d m b z y t s : ℕ} {A : Instance d} {x : Config d}
    {a : Arc d} {w : Word} {p : List (Arc d)}
variable {l N : ℕ} {r r' : ℕ → Config d} {G : List (Arc d)} {x' : Config d}

theorem table_paths : TablePaths := by
  intro d m b z y N hb A B
  constructor
  · rintro ⟨p,hp,hl⟩
    obtain ⟨r,h₀,h₁,hf⟩ := follows_of_run hp
    have h : certifies (candidate d m b z y) r p.length := ⟨h₀,h₁,hf⟩
    have hB : b ≤ B := Nat.le_mul_of_pos_left b (Nat.succ_pos _)
    let xs (i : Fin (p.length+1)) := r i.val
    have pc (i : Fin (p.length+1)) : (xs i).pc < B :=
      (control_bound h hb (Nat.le_of_lt_succ i.isLt)).trans_le hB
    have stock (i : Fin (p.length+1)) (j) : (xs i).stock j < B :=
      (stock_bound h hb (Nat.le_of_lt_succ i.isLt) j).trans_le
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ ((Nat.le_of_lt_succ i.isLt).trans hl)))
    obtain ⟨c,hc,e⟩ := store_rows (hb.trans_le hB) xs pc stock
    exact ⟨p.length,Nat.lt_succ_of_le hl,c,hc,h.congr (fun i hi => e ⟨i,Nat.lt_succ_of_le hi⟩)⟩
  · rintro ⟨l,hl,c,_,hc⟩
    exact hc.short (Nat.le_of_lt_succ hl)

theorem bounded_test : BoundedTest := by
  intro d N w b
  constructor
  · rintro ⟨A,rfl,hp⟩
    obtain ⟨_,hm,z,hz,y,hy,e⟩ := candidates d A _ (size_bounds A).1
    exact ⟨A.graph.length,Nat.lt_succ_of_le hm,z,hz,y,hy,congrArg pack e,e.symm ▸ hp⟩
  · rintro ⟨m,_,z,_,y,_,he,hp⟩
    exact ⟨_,he,hp⟩

end VASS.Ordinary.EvenMachine
