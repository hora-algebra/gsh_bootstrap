module

public import GSH.Early.Device

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k b left α Z e num step : Int} {t : S.tag}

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


variable {entry : Docket S} {o' : Survey A}

def Survey.use (o : Survey A) (v : Int) := {o with span := v}


namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag} {α₀ α₁ : Out p M V}
    {mark : Stamp L.Q} {χ : Block S L.Q}

theorem reduceTicket (eq : v%W.early.horizon=w%W.early.horizon)
    (a : Ticket W.reg W.step W.reach ρ v t u δ) :
    Ticket W.reg W.step W.reach ρ w t u δ := by
  obtain ⟨visible,h,k,i,p,e⟩ := a
  change v%(W.step*W.reg.width)=w%(W.step*W.reg.width) at eq
  obtain ⟨z,m⟩ := Residues.difference eq
  have e' : w=W.reach+(i-z*W.reg.width)*W.step+δ := by
    rw [Int.sub_mul,Int.mul_assoc,Int.mul_comm W.reg.width];omega
  refine ⟨visible,h,k,_,same_width _ ?_ p,e'⟩
  rw [Int.sub_eq_add_neg,←Int.neg_mul,Int.add_mul_emod_self_right]

theorem reduceListed (eq : o₀.span%W.early.horizon=v%W.early.horizon) :
    W.early.Listed o₀ z t u δ w ↔ W.Listed (o₀.use v) z t u δ w :=
  ⟨fun a => ⟨a.live,a.large,a.size,W.reduceTicket eq a.ticket,a.position,a.phase,a.compare⟩,
   fun a => ⟨a.live,a.large,a.size,W.reduceTicket eq.symm a.ticket,a.position,a.phase,a.compare⟩⟩

theorem reduceDisplay (eq : o₀.span%W.early.horizon=v%W.early.horizon) :
    W.early.display (some o₀) z=W.display (some (o₀.use v)) z := by
  funext x;apply propext
  constructor
  · rintro ⟨_,e,t,u,δ,w,y,b⟩
    cases Option.some.inj e
    exact ⟨_,rfl,t,u,δ,w,(W.reduceListed eq).mp y,b⟩
  · rintro ⟨_,e,t,u,δ,w,y,b⟩
    cases Option.some.inj e
    exact ⟨_,rfl,t,u,δ,w,(W.reduceListed eq).mpr y,b⟩

theorem reduceFar (eq : o₀.span%W.early.horizon=v%W.early.horizon) :
    W.early.Far o₀ z t α₀ w ↔ W.Far (o₀.use v) z t α₀ w := by
  constructor
  · rintro ⟨u,δ,i,⟨h,p⟩,q,k⟩
    rw [W.reduceDisplay eq] at p
    exact ⟨u,δ,i,⟨(W.reduceListed eq).mp h,p⟩,q,k⟩
  · rintro ⟨u,δ,i,⟨h,p⟩,q,k⟩
    rw [←W.reduceDisplay eq] at p
    exact ⟨u,δ,i,⟨(W.reduceListed eq).mpr h,p⟩,q,k⟩

end Circuit
end
end GSH.Terminal
