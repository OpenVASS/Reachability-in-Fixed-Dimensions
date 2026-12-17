import Statements.Periods
import Proofs.Upper.Multiple.Theorem

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}
variable {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

namespace Schedule

theorem plain (h : Walk G p a q) (f : Row d) : Schedule G f p a q a a.length := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih =>
    rw [List.length_cons,add_comm];exact .edge ha ih

theorem walk (h : Schedule G f p a q w k) : Walk G p w q := by
  induction h with
  | nil => exact .nil _
  | edge ha _ ih => exact .cons ha ih
  | loop hc _ _ ih => exact (hc.copies _).append ih

theorem insert (h : Schedule G f p a q w k) (hc : Root G a q c)
    (he : n = 1 ∨ Linear.Aligned f (effect c)) :
    ∃ v, Schedule G f p a q v (c.length+1+k) ∧
      ∀ i, effect v i = effect w i + (n : ℤ)*effect c i := by
  induction h with
  | nil p =>
    obtain ⟨r,hr,hw⟩ := hc
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨_,.loop hw he (.nil _),fun i => by rw [effect_append,effect_copies,add_comm]⟩
  | @edge e a q w k ha h ih =>
    obtain ⟨r,hr,hc⟩ := hc
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨_,.loop hc he (.edge ha h),fun i => by rw [effect_append,effect_copies,add_comm]⟩
    · obtain ⟨v,hv,ht⟩ := ih ⟨r,hr,hc⟩
      rw [add_left_comm _ 1 k]
      exact ⟨_,.edge ha hv,fun i => by rw [effect_cons,effect_cons,ht,add_assoc]⟩
  | @loop p a q w k u m hu hh _ ih =>
    obtain ⟨v,hv,ht⟩ := ih hc
    rw [add_left_comm _ (u.length+1) k]
    exact ⟨_,.loop hu hh hv,fun i => by rw [effect_append,effect_append,ht,add_assoc]⟩

theorem literals (h : Schedule G f p a q w k) (hs : Usable G a cs) :
    ∃ v, Schedule G f p a q v (cs.flatten.length+cs.length+k) ∧
      ∀ i, effect v i = effect w i + effect cs.flatten i := by
  induction cs with
  | nil => exact ⟨w,by simpa using h,by simp⟩
  | cons c cs ih =>
    obtain ⟨u,hu,he⟩ := ih (hs.mono (fun _ h => List.mem_cons_of_mem _ h))
    obtain ⟨hc,ht⟩ := hs c List.mem_cons_self
    obtain ⟨v,hv,hg⟩ := hu.insert (n := 1) (root_of_simple hc ht q) (.inl rfl)
    refine ⟨v,?_,?_⟩
    · rw [List.flatten_cons,List.length_append,List.length_cons]
      convert hv using 1
      omega
    · intro i
      rw [hg,he,List.flatten_cons,effect_append,Nat.cast_one,one_mul]
      omega

end Schedule
end VASS.Ordinary.Raw.Plane
