import Proofs.Upper.UniformGain.Replace

namespace VASS.Ordinary.Travel
open Linear

variable {d p q L V M E k N B : ℕ} {G w u v b : List (Arc d)} {S C U : Finset (Fin d)}
    {a : Loop d} {l : List (Loop d)}
variable {bs : List (List (Arc d))}

theorem partition_all (s : List (Loop d))
    (h : ∀ a ∈ s, ∃ bs : List (List (Arc d)), a.word.Perm bs.flatten ∧
      ∀ b ∈ bs, Available G S C l B N V k E b) :
    ∃ bs : List (List (Arc d)), (s.map Loop.word).flatten.Perm bs.flatten ∧
      ∀ b ∈ bs, Available G S C l B N V k E b := by
  induction s with
  | nil => exact ⟨[],.refl _,by simp⟩
  | cons a s ih =>
    obtain ⟨as,hp,ha⟩ := h _ List.mem_cons_self
    obtain ⟨bs,hq,hb⟩ := ih fun _ he => h _ (List.mem_cons_of_mem _ he)
    refine ⟨as ++ bs,?_,fun b he => (List.mem_append.mp he).elim (ha b) (hb b)⟩
    rw [List.map_cons,List.flatten_cons,List.flatten_append]
    exact hp.append hq

theorem gain_sum (s : List (Loop d)) (i : Fin d) :
    effect (s.map Loop.word).flatten i = (s.map fun a => a.gain i).sum := by
  rw [effect_flatten,List.map_map];rfl

theorem combine (bs : List (List (Arc d))) (h : ∀ b ∈ bs, Available G S C l B N V k E b) :
    ∃ s : List (Loop d), (∀ a ∈ s, a.valid G S C ∧ a.fromOld l) ∧
      (s.map Loop.word).flatten.length + s.length ≤ bs.length * (N+1) ∧
      Pays d (bs.length*V) k E (effect bs.flatten) (effect (s.map Loop.word).flatten) := by
  induction bs with
  | nil => exact ⟨[],by simp,by simp,by simp [Pays]⟩
  | cons b bs ih =>
    obtain ⟨s,hs,hl,hp⟩ := ih fun _ e => h _ (List.mem_cons_of_mem _ e)
    obtain ⟨a,ha,ho,hn,he⟩ := (h b List.mem_cons_self).visit
    refine ⟨a::s,?_,?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨ha,ho⟩
      · exact hs _ hc
    · rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,List.length_cons,
        Nat.succ_mul]
      omega
    · intro i
      have ha := he i
      have hs := hp i
      unfold Loop.gain at ha
      rw [List.map_cons,List.flatten_cons,List.flatten_cons,effect_append,effect_append,
        List.length_cons,Nat.succ_mul,Nat.cast_add,add_mul,mul_add,mul_add,mul_add]
      omega

theorem Pays.strict {b e : Row d} (h : Pays d V k E b e) (hk : 0 < k)
    (he : V < E) (i : Fin d) (hi : 0 < b i) : 0 < e i := by
  have hv := h i
  have h₁ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Int.natCast_nonneg k)
    (show 1 ≤ b i from hi)) (Int.natCast_nonneg E)
  have h₂ := mul_lt_mul_of_pos_right (show (V : ℤ) < E by exact_mod_cast he)
    (show (0 : ℤ) < k by exact_mod_cast hk)
  by_contra! hn
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg E) hn
  omega

end VASS.Ordinary.Travel
