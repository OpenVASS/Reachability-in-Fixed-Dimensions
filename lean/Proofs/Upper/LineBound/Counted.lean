import Proofs.Upper.LineBound.Few

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

/-- Charge one slot only to a genuine period. A literal cycle of
the division remainder is part of the fixed word. -/
inductive Counted (G : List (Arc d)) (y : Row d) :
    ℕ → List (Arc d) → ℕ → List (Arc d) → ℕ → ℕ → Prop
  | nil (p) : Counted G y p [] p [] 0 0
  | edge {e a q w k t} : e ∈ G → Counted G y e.dst a q w k t →
      Counted G y e.src (e :: a) q (e :: w) (1+k) t
  | loop {p a q w k t c n m} : Walk G p c p →
      (n = 1 ∧ m = 0 ∨ Linear.Aligned y (effect c) ∧ m = 1) →
      Counted G y p a q w k t → Counted G y p a q (copies c n ++ w) (c.length+1+k) (m+t)

namespace Counted

theorem forget (h : Counted G f p a q w k t) : Schedule G f p a q w k := by
  induction h with
  | nil => exact .nil _
  | edge ha _ ih => exact .edge ha ih
  | loop hc hh _ ih => exact .loop hc (hh.imp And.left And.left) ih

theorem plain (h : Walk G p a q) (f : Row d) : Counted G f p a q a a.length 0 := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih =>
    rw [List.length_cons,add_comm];exact .edge ha ih

theorem insert (h : Counted G f p a q w k t) (hc : Root G a q c)
    (he : n = 1 ∧ M = 0 ∨ Linear.Aligned f (effect c) ∧ M = 1) :
    ∃ v, Counted G f p a q v (c.length+1+k) (M+t) ∧
      ∀ i, effect v i = effect w i + (n : ℤ)*effect c i := by
  induction h with
  | nil p =>
    obtain ⟨r,hr,hw⟩ := hc
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨_,.loop hw he (.nil _),fun i => by rw [effect_append,effect_copies,add_comm]⟩
  | @edge e a q w k t ha h ih =>
    obtain ⟨r,hr,hc⟩ := hc
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨_,.loop hc he (.edge ha h),fun i => by rw [effect_append,effect_copies,add_comm]⟩
    · obtain ⟨v,hv,ht⟩ := ih ⟨r,hr,hc⟩
      rw [add_left_comm _ 1 k]
      exact ⟨_,.edge ha hv,fun i => by rw [effect_cons,effect_cons,ht,add_assoc]⟩
  | @loop p a q w k t u m l hu hh _ ih =>
    obtain ⟨v,hv,ht⟩ := ih hc
    rw [add_left_comm _ (u.length+1) k,add_left_comm M l t]
    exact ⟨_,.loop hu hh hv,fun i => by rw [effect_append,effect_append,ht,add_assoc]⟩

theorem literals (h : Counted G f p a q w k t) (hs : Usable G a cs) :
    ∃ v, Counted G f p a q v (cs.flatten.length+cs.length+k) t ∧
      ∀ i, effect v i = effect w i + effect cs.flatten i := by
  induction cs with
  | nil => exact ⟨w,by simpa using h,by simp⟩
  | cons c cs ih =>
    obtain ⟨u,hu,he⟩ := ih (hs.mono (fun _ h => List.mem_cons_of_mem _ h))
    obtain ⟨hc,ht⟩ := hs c List.mem_cons_self
    obtain ⟨v,hv,hg⟩ := hu.insert (n := 1) (M := 0) (root_of_simple hc ht q) (.inl ⟨rfl,rfl⟩)
    refine ⟨v,?_,?_⟩
    · rw [List.flatten_cons,List.length_append,List.length_cons]
      rw [zero_add] at hv
      convert hv using 1
      omega
    · intro i
      rw [hg,he,List.flatten_cons,effect_append,Nat.cast_one,one_mul]
      omega

end Counted

end VASS.Ordinary.Raw.Plane
