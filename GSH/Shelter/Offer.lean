module

public import GSH.Shelter.Motion

@[expose] public section

/-!
If every ordinary spare is usable keep the whole family. If any
one is lost to a count or a power, expose the corresponding long
run first. The extra instruction, auxiliary low data and spare
demands can be chosen afterwards.
-/
set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {k left α Z e num step : Int} {t : S.tag}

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

variable {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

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


variable {live : Int → Prop} {u' v' v₂ a₀' qa y' δ₀ : Int}

variable {v₀' v₁' : Int} {γ : H} {ℓ' : Int}


def Away (cmd : Station.Calls p M V B K.n) (name : Call p M V)
    (f : High.Line A) (good live : Int → Prop) (screen : Grid) (x z : Int)
    (family : High.Family K.n) (display : Int → Prop) (slot : Fin n) (c₀ : Int) :=
  W.ordinary cmd name f good screen x z family display slot c₀ ∧ W.Open f good live c₀

def Emergency (C₁ : Harness C₀ π) (clock : Clock D a₀)
    (f : High.Line A) (good : Int → Prop) (x z δ : Int)
    (family : High.Family K.n) (j : Pitch π) (g : High.Line A)
    (ℓ r left m : Int) :=
  W.Harbor f good x j g ℓ r left m ∧ S.Shape (High.shift f x) z family ∧ (
    (covers S family x ℓ ∧ Inner S family f g x ∧ 30*N.s.C≤m ∧
     ∀ (J₁ : Instructions D M V) (O : Option (Survey A)) (assign : S.tag → Int → Int → Y),
      Nonempty (clock.Spares J₁.requests f δ π.d 0
        (W.Lifted C₁ f good j g x z r left m J₁.call (W.display O z) assign))) ∨
    (j.q≤L.Q ∧ W.Spent (j:=j) x r m ∧
     ∀ (J₁ : Instructions D M V) (screen : Grid) (O : Option (Survey A)),
      ∃ role k, format S family f g x role j.q k ∧ Nonempty
        (clock.Spares J₁.requests f δ π.d 0
          (W.Standby f good screen j g x z r left m k role J₁.call (W.display O z)))))

theorem availability
    (h : W.Local) (a : Digit S.F.N z) (clean : cmd.mark=none)
    (clock : Clock D a₀) (tune : Pilot.Tune G a₀)
    (common : Pilot.Common a₀ π.d K.τ W.num)
    (room : S.Room L f x π.d δ) (seen : W.Prospects f good live x)
    (fresh : ∀ a, good a → live a)
    (C₁ : Harness C₀ π) (J₀ : Instructions D M V)
    (screen : Grid) (O : Option (Survey A)) :
    ∃ family : High.Family K.n,
      Nonempty (clock.Spares J₀.requests f δ π.d L.m
        (W.Away cmd J₀.call f good live screen x z family (W.display O z))) ∨
      ∃ j g ℓ r left m, W.Emergency C₁ clock f good x z δ family j g ℓ r left m := by
  obtain ⟨family,⟨seats⟩⟩ := W.ordinarySupply h.budget h.halo a clean clock tune
    room J₀ good screen O
  refine ⟨family,?_⟩
  by_cases lost : ∃ s, ¬W.Open f good live (seats.spot s)
  · right
    obtain ⟨s,fail⟩ := lost
    obtain ⟨t,y,veto,real,_⟩ := seats.taken s
    obtain ⟨j,g,ℓ,r,left,m,u,rescue⟩ :=
      W.paused h seen fresh real.2.2.2.2.2.1.1 real.2.1 fail
    have shape := real.2.2.2.1
    refine ⟨j,g,ℓ,r,left,m,u,shape,?_⟩
    rcases rescue with ⟨hi,p,f⟩ | ⟨small,use⟩
    · exact .inl ⟨p,original p u,hi,fun J₁ O assign =>
        W.lifted h a clock common room u hi f J₁ O C₁ assign⟩
    · exact .inr ⟨small,use,W.stationary h a clock tune room shape u small use⟩
  left
  exact ⟨seats.spot,seats.separate,seats.pass,fun s =>
    ⟨seats.taken s,byContradiction (fun k => lost ⟨s,k⟩)⟩,seats.calibrated,seats.centers⟩

end Circuit
end
end GSH.Terminal

