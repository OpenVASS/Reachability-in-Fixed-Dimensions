import Proofs.Upper.Exchange.Packet

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n m k p q a b t L M N : ℕ} {d g : ℕ → ℤ} {h u v : Trace}
    {x y : Bool} {f : ℕ → ℕ}
variable {I : Type} {s t : Finset I} {P Q : Packet} {A B : I → Packet}
variable {S : Key → Packet} {a₀ b₀ : Key → ℕ}

def one (t k : Key) : ℕ := if k = t then 1 else 0

def mix (S : Key → Packet) (z : Key → ℕ) := ∑ k, z k • S k

@[simp] theorem mass_one (t : Key) : ∑ k, one t k = 1 := by simp [one]

@[simp] theorem mix_one (S : Key → Packet) (t : Key) : mix S (one t) = S t := by
  simp [mix,one,ite_smul]

@[simp] theorem mix_zero (S : Key → Packet) : mix S 0 = 0 := by simp [mix]

structure Offers (n L : ℕ) (d g : ℕ → ℤ) (P : Packet) (S : Key → Packet)
    (a b : Key → ℕ) : Prop where
  top : Coincide n d (mix S a) P
  low : Coincide n d (mix S b) P
  left : ∑ k, a k ≤ load P
  right : ∑ k, b k ≤ load P
  bound : 0 ≤ score g (mix S a).2.2 n - score g P.2.2 n ∧
    score g (mix S a).2.2 n - score g P.2.2 n ≤ (span n L : ℤ) ∧
    score g (mix S a).2.2 n - score g (mix S b).2.2 n ≤ (span n L : ℤ)
  cheap : score g (mix S b).2.2 n ≤ ((load P*L : ℕ) : ℤ)

theorem options (d : ℕ → ℤ) (hg : ∀ j < n, (g j).natAbs ≤ L) :
    ∃ S, (∀ t, Admissible n d g L (S t)) ∧
      ∀ P, Profile n d g L P → ∃ a b, Offers n L d g P S a b := by
  classical
  obtain ⟨hi,lo,h⟩ := binary_choice n L d g hg
  let fn (t : Key) : Packet := horizontal
    (if t.1 then hi t.2.1 t.2.2 else lo t.2.1 t.2.2)
  let S := fun t => if Admissible n d g L (fn t) then fn t else 0
  refine ⟨S,fun t => ?_,?_⟩
  · dsimp [S];split
    · assumption
    · exact admissible_zero
  intro P hP
  rcases hP with ⟨u,hu,rfl⟩|⟨h₁,_,h₃,h₄,h₅⟩
  · let v := hi (u 0) (u n)
    let w := lo (u 0) (u n)
    obtain ⟨hv,hv',ht,hw,hw',he⟩ := h u hu
    have h₁ : Admissible n d g L (horizontal v) :=
      ⟨inside_level hv.1,small_level ..,hv'⟩
    have h₂ : Admissible n d g L (horizontal w) :=
      ⟨inside_level hw.1,small_level ..,hw'⟩
    have h₃ : S (true,u 0,u n) = horizontal v := if_pos h₁
    have h₄ : S (false,u 0,u n) = horizontal w := if_pos h₂
    refine ⟨one (true,u 0,u n),one (false,u 0,u n),?_⟩
    constructor <;> simp only [mix_one,h₃,h₄,mass_one,horizontal_load,one_mul]
    · exact same hu hv
    · exact same hu hw
    · exact le_rfl
    · exact le_rfl
    · have := score_abs hg u le_rfl
      have := score_abs hg v le_rfl
      have := score_abs hg w le_rfl
      change score g (jump u) n ≤ score g (jump v) n at ht
      dsimp only [horizontal,span]
      omega
    · exact he
  · refine ⟨0,0,?_⟩
    constructor <;> try simp only [mix_zero]
    · exact unchanged h₁ h₃
    · exact unchanged h₁ h₃
    · simp
    · simp
    · simp only [Prod.snd_zero,score_null,span]
      omega
    · simp [h₃]

end VASS.Ordinary.Raw.Reward.Layers
