module

public import GSH.Correspond.Literal

@[expose] public section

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

def pairedScreen (C₀ : Equipment S D L.Q) (t : S.tag) : Screen :=
  match S.F.claim t with
  | none => .absent
  | some (a,b) => ⟨some (C₀.info a).informed.1, some (C₀.info b).informed.1, (C₀.info b).banned⟩

theorem paired (C₀ : Equipment S D L.Q) (l : S.F.L t v) (r : S.F.R t y) :
    cover C₀ (v+y)=pairedScreen C₀ t := by
  unfold cover pairedScreen
  rw [(S.F.agree l r).2.2.1];rfl

def proposal (C₁ : Harness C₀ π) (N : CountClock.Machine π I Y c)
    (j : Pitch π) (i : S.tag) (w₁ : N.Arm) (h' : H) (c₀ r y tail : Int) :=
  if π.plain i then
    N.action j (r-(c₀+y)) (pairedScreen C₀ i) .absent (fun _ => True)
  else
    informedRead C₁ N j w₁ h' y tail (pairedScreen C₀ i) .absent (fun _ => True)

/-- These are all conditions obtained at one side of an actual or
tested alternative in a deep, still pure contact. The residual
proposal is independent of the past of the earlier sender. -/
structure Confirm (C₁ : Harness C₀ π) (o : Survey A)
    (j : Pitch π) (g : High.Line A) (x left r c₀ v e y α m tail pad drop : Int)
    (i : S.tag) (h h' : H) (a₁ w₁ : N.Arm) : Prop where
  source : Inlet C₁ N W.reg j g W.step x left c₀ i v e α h a₁
  target : Outlet C₁ N W.reg j g W.step r c₀ i h' w₁
  left_ok : S.F.L i v
  right_ok : S.F.R i y
  joins : N.Contact m pad (.long a₁) (.long w₁)
  time : o.represent N j (r-(x+(v+y)))
  enough : o.informed=true ∨ N.action j (r-(x+(v+y)))
    (pairedScreen C₀ i) .absent (fun _ => True)=none
  counts : r-left-tail=j.q*m+drop*(j.q*N.s.period)
  near : -π.Z≤tail-(x-left+(v+y)) ∧ tail-(x-left+(v+y))≤π.Z

namespace Confirm
variable {W} (b : W.Confirm C₁ o₀ j g x left r c₀ v e y α m tail pad drop i h h' a₁ w₁)
include b

theorem alone (B : Type) :
    informed C₀ N B (v+y) (some o₀)=
    (N.action j (r-(x+(v+y))) (pairedScreen C₀ i) .absent (fun _ => True)).map
      (fun t => direct S t (S.east t) none) := by
  cases m : o₀.informed
  · have a := b.enough.resolve_left (by simp [m])
    rw [not_stated C₀ N B _ m,a];rfl
  · rw [stated C₀ B _ b.time m,indication,paired C₀ b.left_ok b.right_ok]

theorem on {B : Type} (safe : π.plain i=true ∨ a₁.tag=w₁.tag) :
    informed C₀ N B (v+y) (some o₀)=
      (proposal C₁ N j i w₁ h' c₀ r y tail).map
        (fun t => direct S t (S.east t) none) := by
  rw [b.alone,proposal];split
  next idle =>
    rw [(b.source.passive b.target b.joins rfl idle (z:=v+y) rfl).1]
  next live =>
    rw [(b.source.active b.target b.joins (safe.resolve_left live)
      (by simpa using live) rfl b.counts b.near).1]

end Confirm
end Circuit
end
end GSH.Terminal
