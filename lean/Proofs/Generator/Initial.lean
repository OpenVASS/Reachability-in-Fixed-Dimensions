import Proofs.Generator.Countdown

/-! Initial scale and amount. Repeating zero times is harmless for the
one-sided safety guarantee. The exact branch uses a positive multiple. -/

namespace VASS.Gen

open Action

def nu (n : ℕ) := 2*(n+1)
theorem nu_pos (n : ℕ) : 0 < nu n := by unfold nu;omega

def base (n z : ℕ) := nu n * (z+1)
def seed (n z t : ℕ) : Bank := (base n z,0,0,(base n z * (t+1) + z : ℕ))

def zeroCore (n : ℕ) : Core := ((0,0,0),blank n,0)
def setup (n z t : ℕ) : Action Core :=
  (keep ⊗ₐ put z ⊗ₐ keep) ⊗ₐ fibre (fun _ => (flow (seed n z t)).star)

def prefixGen (n a : ℕ) := setup n (4*a) (a+1) ;;ₐ generate n (a+1)

def output (n a : ℕ) := (H (kappa n) (n+1))^[a+1] (4*a)

theorem output_ge (n a : ℕ) : 4 * F (n+4) a ≤ output n a :=
  final_growth (κ := kappa n) (by unfold kappa;omega) _ _

variable {X : Type} {V : (X → ℕ) → Prop}

theorem credit {D : ℕ} (hD : 0 < D) {n : X → ℕ} (hn : Arithmetic V n) :
    Writes V (liquid D) (fun x => changeBy (n x)) := by
  apply (write_plus hD (hn.mul (.const D))).congr
  intro i a b
  simp only [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity : (D:ℚ) ≠ 0)]

theorem seed_code {D : ℕ} (hD : 0 < D) (n : ℕ) {z t : X → ℕ}
    (hz : Arithmetic V z) (ht : Arithmetic V t) :
    Writes V (bankRead D) (fun i => flow (seed n (z i) (t i))) := by
  have hb : Arithmetic V (fun i => base n (z i)) :=
    (Arithmetic.const (nu n)).mul (hz.add (.const 1))
  have he := credit hD (V := V) (.const 0)
  apply ((credit hD hb).tensor (he.tensor (he.tensor
    (credit hD ((hb.mul (ht.add (.const 1))).add hz))))).congr
  intro i a b
  rw [flow_iff]
  simp only [seed,Bank.m,Bank.t,Bank.park,Bank.amt,Nat.cast_zero]

theorem setup_code {D : ℕ} (hD : 0 < D) (n : ℕ) {z t : X → ℕ}
    (hz : Arithmetic V z) (ht : Arithmetic V t) :
    Writes V (coreRead n D) (fun i => setup n (z i) (t i)) :=
  (idle.tensor ((put_write hz).tensor Writes.skip)).tensor
    (store_all (seed_code hD n hz ht).star n)

theorem prefix_code (n : ℕ) {a : X → ℕ} (ha : Arithmetic V a) :
    Multiples (fun D => Writes V (coreRead n D) (fun i => prefixGen n (a i))) :=
  (generate_code n (ha.add (.const 1))).mono fun _ hD h =>
    (setup_code hD n ((Arithmetic.const 4).mul ha) (ha.add (.const 1))).seq h

theorem seed_tight (n z t : ℕ) : Tight (blank n ++ [t]) 0 z (seed n z t) := by
  have hp := nu_pos n
  have hb : 0 < base n z := Nat.mul_pos hp (by omega)
  refine ⟨⟨⟨Nat.cast_nonneg _,le_rfl,le_rfl,Nat.cast_nonneg _⟩,?_⟩,?_⟩
  · rw [Prices.flat_slack,initial_price]
    simp only [seed,Bank.scale,Bank.amt,Bank.m,Bank.t,Bank.park,add_zero,base,nu,theta]
    push_cast
    field_simp
    ring
  · simp [seed,Bank.scale,Bank.m,Bank.t,Bank.park,hb]

theorem flow_rep {u a b : Bank} {n : ℕ} (e : (flow u).rep n a b) :
    b = a + (n:ℚ) • u := by
  induction n generalizing a with
  | zero => change a = b at e;simp [e]
  | succ n ih =>
    obtain ⟨c,⟨rfl,_⟩,g⟩ := e
    rw [ih g,Nat.cast_succ,add_smul,one_smul,add_comm ((n:ℚ) • u),add_assoc]

theorem setup_sound {n z t : ℕ} {u : Core} (h : setup n z t (zeroCore n) u) : Form n t u := by
  rcases u with ⟨⟨a,b,c⟩,d,v⟩
  obtain ⟨⟨ha,hb,hc⟩,hd,hv⟩ := h
  change 0 = a at ha
  change b = 0+z at hb
  change 0 = c at hc
  change blank n = d at hd
  change (flow (seed n z t)).star 0 v at hv
  obtain ⟨k,hk⟩ := star_iff.mp hv
  have he := flow_rep hk
  rw [zero_add] at he
  subst a b c d v
  obtain ⟨⟨ok,eq⟩,_⟩ := seed_tight n z t
  refine ⟨blank_length _,scaled_ok k ok,?_⟩
  rw [Prices.flat_slack] at eq
  simp only [argument,Nat.zero_add,Nat.add_zero,Prices.flat_slack,Bank.amt_mul,Bank.scale_mul]
  exact le_of_eq (by linarith [congrArg (fun r : ℚ => (k:ℚ)*r) eq])

theorem setup_full (n z t k : ℕ) :
    setup n z t (zeroCore n) ((0,z,0),blank n,Dilation k (seed n z t)) := by
  have hs := (seed_tight n z t).1.1
  refine ⟨⟨rfl,(Nat.zero_add _).symm,rfl⟩,rfl,star_iff.mpr ⟨k,?_⟩⟩
  exact ((Full.flow _).rep _)
    (show Bank.OK 0 from ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩) (scaled_ok k hs) (zero_add _).symm

theorem prefix_full (n a : ℕ) :
    ∃ b : Bank, Tight (blank n ++ [0]) 0 (output n a) b ∧ b.t = 0 ∧ b.park = 0 ∧
      Multiples (fun k => prefixGen n a (zeroCore n)
        ((0,output n a,0),blank n,Dilation k b)) := by
  obtain ⟨b,e,hb,ht,hp⟩ := generate_full (seed_tight n (4*a) (a+1))
  exact ⟨b,hb,ht,hp,Multiples.mono e fun k _ h => ⟨_,setup_full n (4*a) (a+1) k,h⟩⟩

theorem prefix_sound {n a : ℕ} {u : Core} (h : prefixGen n a (zeroCore n) u) : Form n 0 u := by
  obtain ⟨x,e,g⟩ := h
  exact generate_sound g (setup_sound e)

end VASS.Gen
