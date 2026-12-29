module

public import GSH.Lookout.Bands

@[expose] public section

/-!
The two further ordinary-right exclusions use literal letters.
At the actual end live is false, so a suffix shorter than
the requested length can never cause either rejection.
-/
set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

open Mix Mix.Rounding
variable {y₀ p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

variable {src : Inlet C₁ N W.reg j g W.step x left c₀ t u e α h a₁}
    {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

variable {z' : Int} {mark : Stamp L.Q} {χ : Block S L.Q}
  {s₀ : Short L.Q o₀.q o₀.phase} {s₁ : Short L.Q o₁.q o₁.phase}

open Mix.Tiles
variable {screen : Grid} {span : Int} {ζ : Int → Int} {c₁ x₂ : Int}

variable {good : Int → Prop} {f' g' : High.Line A} {pitch : Pitch π}
    {len len' dist mark₀ mark₁ : Int} {family : High.Family K.n}

open Mix.Period

variable {cmd : Station.Calls p M V B K.n}
   {display : Int → Prop}


def threshold (S : Station K G) := 100*S.width
def gate (S : Station K G) := 400*S.width

def literal (f : High.Line A) (live : Int → Prop) (x v : Int)
    (j : Pitch π) (g : High.Line A) :=
  Least j.q g ∧ Same x (x+v) f g ∧ (∀ i, x≤i → i<x+v → live i)

def widePower (f : High.Line A) (live : Int → Prop) (c₀ : Int) :=
  ∃ (h : Int) (j : Pitch π) (g : High.Line A), 0≤h ∧ h≤G.pad ∧
    literal f live (c₀+h) (j.q*(40*N.s.C)) j g

def tinyPower (f : High.Line A) (live : Int → Prop) (c₀ : Int) :=
  ∃ (j : Pitch π) (g : High.Line A), j.q≤L.Q ∧ literal f live c₀ (100*W.Ys) j g

structure Open (f : High.Line A) (good live : Int → Prop) (c₀ : Int) : Prop where
  huge : ¬widePower (N:=N) f live c₀
  tiny : ¬W.tinyPower f live c₀
  ban : W.restriction f good (threshold S) c₀

theorem tinyEnds (b : W.Open f good veto c₀)
    (s : Short L.Q j.q g)
    (a : Same c₀ r f g) (live : ∀ i, c₀≤i → i<r → veto i) :
    r-c₀<100*W.Ys := by
  apply Int.lt_of_not_ge
  intro h
  exact b.tiny ⟨j,g,s.small,s.least,fun _ u v => a _ u (by omega),
    fun _ u v => live _ u (by omega)⟩

theorem primitive (bound : p₀≤x+S.width) 
    (start : x₁≤p₀+G.pad) :
    x₁≤x+threshold S := by
  have : G.pad<S.F.a := S.B.lower_bound
  have := S.width_bounds
  unfold threshold Station.width at *
  omega

theorem ordinaryStart (a : S.F.L t v) (b : (S.F.info t).1=.ordinary family)
    (cut : c₀=x+v) :
    x≤c₀ ∧ c₀+G.pad≤x+(S.F.lev (family.h.val+1)).W ∧ c₀≤x+S.width := by
  have bound : v+G.pad≤(S.F.lev (family.h.val+1)).W := S.B.band_margin a b
  have lo := (S.F.left a).1
  have pos := G.pp
  let h := family.h.val
  have ok : h<K.n := family.h.isLt
  have means : (S.F.lev (h+1)).M≤(S.F.lev K.n).M := (S.F.grow (Nat.succ_le_of_lt ok) (Nat.le_refl K.n)).2
  rcases S.F.strong ok with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  dsimp only [h] at *
  unfold Station.width
  omega

end Circuit
end
end GSH.Terminal

