import Proofs.Upper.Reward.Slope

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

theorem zero_walk (hp : π.Proper G) (hw : Walk G p w q)
    (he : π.potential q = cost π.row w + π.potential p) :
    Walk (unpaid π G) p w q := by
  induction hw with
  | nil => exact .nil _
  | cons ha hw ih =>
    have h₁ := hp.walk hw
    have h₂ := hp.1 _ ha
    rw [cost_cons] at he
    refine .cons (Price.mem_free.mpr ⟨ha,?_⟩) (ih ?_) <;> unfold Price.fee at * <;> omega

theorem unpaid_cycle (hp : π.Proper G) (hw : SimpleCycle G w)
    (he : cost π.row w = 0) : SimpleCycle (unpaid π G) w := by
  obtain ⟨⟨p,hp'⟩,hh⟩ := hw
  exact ⟨⟨p,zero_walk hp hp' (by omega)⟩,hh⟩

def excess (i k : Fin d) (σ a b : ℤ) (w : List (Arc d)) :=
  b*gain k σ w - a*effect w i

theorem excess_add : excess i k σ a b (u++v) = excess i k σ a b u + excess i k σ a b v := by
  simp only [excess,gain_append,effect_append]
  ring

theorem excess_perm (h : w.Perm u) : excess i k σ a b w = excess i k σ a b u := by
  simp only [excess,gain,effect_perm h]

theorem excess_list (cs : List (List (Arc d))) (hc : ∀ c ∈ cs, SimpleCycle G c)
    (h : ∀ c, SimpleCycle G c → excess i k σ a b c ≤ x*cost π.row c) :
    excess i k σ a b cs.flatten ≤ x*cost π.row cs.flatten := by
  induction cs with
  | nil => simp [excess,gain]
  | cons c cs ih =>
    rw [List.flatten_cons,excess_add,cost_append,mul_add]
    exact add_le_add (h c (hc _ List.mem_cons_self))
      (ih fun _ he => hc _ (List.mem_cons_of_mem _ he))

theorem no_loop (h : Slope G i k σ L) : ¬Repeatable G i k σ := by
  rintro ⟨p,w,hw,hi,hg⟩
  obtain ⟨a,b,hb,_,_,he⟩ := h
  obtain ⟨cs,hc,hp⟩ := hw.cycles
  have hs : excess i k σ a b cs.flatten ≤ 0 := by
    clear hp
    induction cs with
    | nil => simp [excess,gain]
    | cons c cs ih =>
      rw [List.flatten_cons,excess_add]
      exact add_nonpos (sub_nonpos.mpr (he _ (hc _ List.mem_cons_self)))
        (ih fun _ hh => hc _ (List.mem_cons_of_mem _ hh))
  rw [← excess_perm hp,excess,hi,mul_zero,sub_zero] at hs
  exact (mul_pos hb hg).not_ge hs

end VASS.Ordinary.Raw.Reward
