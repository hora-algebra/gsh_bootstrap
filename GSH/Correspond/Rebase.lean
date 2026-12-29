module

public import GSH.Correspond.Broad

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

theorem rebased
    (first : Guards.Origin W.reg.book W.reg.m e opt)
    (second : Guards.Origin W.reg.book W.reg.m k' opt)
    (read : Guards.Proposal W.reg.book W.reg.m k t u)
    (fresh : some t≠opt) :
    Guards.Proposal W.reg.book W.reg.m (k-e+k') t u := by
  refine ⟨?_,?_⟩
  · have h := (read.global.sub first.code).add second.code
    rwa [Int.sub_add_cancel] at h
  · have h := ((Guards.relative_decode _ _ _ read first).resolve_left (fun e => fresh e.1)).2
    have f : k'%W.reg.m t=0 := by
      cases opt with
      | none =>
        change k'=0 at second
        rw [second,Int.zero_emod]
      | some a =>
        change ∃ v, Guards.Lift W.reg.book W.reg.m k' a v at second
        obtain ⟨_,m⟩ := second
        exact m.foreign t (fun e => fresh (congrArg some e))
    rw [Int.add_emod,f,Int.add_zero,Int.emod_emod,h]

theorem air
    (base : W.Scope (j:=j) o₀ x z r c₀ v e opt)
    (other : W.Scope (j:=j) o₁ x₁ z' r c₀ v' k' opt)
    (sum : z-v=z'-v')
    (deep : e=0 ∨ 10*W.Ys≤r-c₀)
    (read : Ticket W.reg W.step W.reach (4*π.d) o₀.span t u δ)
    (screen : permit N W.reg false t' y W.step (r-c₀)) :
    Ticket W.reg W.step W.reach (4*π.d) o₁.span t u δ := by
  have wide := W.wide;have pos := W.size
  obtain ⟨k,p,cnt,f,g⟩ := base.present read (by omega)
  obtain ⟨a,b,d,_⟩ := read
  have strict : e<k := by
    by_cases eq : e=k
    · subst e;have := base.nominal;omega
    · omega
  have h := (base.earlier p cnt strict (by omega)).1
  have fresh : some t≠opt := by
    intro same
    obtain ⟨_,zero⟩ := (Guards.relative_decode _ _ _ p base.origin).resolve_right
      (fun e => e.1.1 same)
    exact screen _ (by omega) h.near (.inl zero)
  refine W.receipt other.reading
    ⟨a,b,d,k-e+k',W.rebased base.origin other.origin p fresh,?_⟩
  rw [Int.add_mul,Int.sub_mul]
  have := base.start;have := other.start;omega

end Circuit
end
end GSH.Terminal
