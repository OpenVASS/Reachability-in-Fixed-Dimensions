import Proofs.Upper.ResidueStops.Travel

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

namespace Register

open Access
noncomputable section

variable {hd : 0 < D} {g : Digits d D}

variable {f : Check d → Site d} {R : List (Arc d) → Site d → Prop}

theorem contains_stop {v : List (Event d)} (he : e = b ++ .stop j :: v) :
    j ∈ marks e := by simp [he]

theorem Coded.stop_step (hp : Y.pc = p) (hx : R [] Y)
    (h : Coded G hd S p w r t R g q e f) :
    ∃ b f', Coded G hd S p w r (Y::t) R g q b f' := by
  let j : Check d := ⟨pack p g,t.length,fun i => min (Y.old i).toNat (allowance S)⟩
  let f' := Function.update f j Y
  have he : f' j = Y := Function.update_self _ _ _
  have ht (k) (hk : k ∈ marks e) : f' k = f k :=
    Function.update_of_ne (show k ≠ j from fun he => (h.names _ hk).ne
      (congrArg Check.name he)) _ _
  refine ⟨.stop j :: e,f',h.finish,Script.stop (j := j) h.route,h.word,?_,?_,?_,?_,?_,?_⟩
  · rw [Layer.marks_stop,List.map_cons,he,List.map_congr_left ht,h.sites]
  · rw [Layer.marks_stop,List.map_cons,List.nodup_cons]
    refine ⟨?_,h.distinct⟩
    rintro hm
    obtain ⟨k,hk,hne⟩ := List.mem_map.mp hm
    exact (h.names _ hk).ne hne
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (h.names _ hk)
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · rw [he,hp];exact (original_pack ..).symm
    rw [ht k hk];exact h.control _ hk
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · rw [he];exact fun _ => rfl
    rw [ht k hk];exact h.checks _ hk
  · intro u k v h₁
    cases u with
    | nil =>
      have hk : k = j := (Event.stop.inj (List.cons.inj h₁).1).symm
      rw [hk,he]
      exact hx
    | cons a u =>
      have hh := List.cons.inj h₁
      rw [← hh.1,Layer.bare_stop,ht k (contains_stop hh.2)]
      exact h.atStop _ _ _ hh.2

end
end Register
end VASS.Ordinary.Raw.Terminal
