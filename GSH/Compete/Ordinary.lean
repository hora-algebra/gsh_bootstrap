module

public import GSH.Compete.Review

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

open Mix.Tiles
variable {screen : Grid} {span : Int} {ζ : Int → Int} {c₁ x₂ : Int}

def promised (_W : Circuit L C₀ N) (o : Survey A) (i t' : S.tag) :=
  o.informed=true → ∃ j w m, o.represent N j w ∧
    N.transport j w m (omitGroup π i) ∧
    N.sufficient j m (omitGroup π t') (C₀.label t').banned

theorem spoken
    (rep : o₀.represent N j (r-(x+z))) (start : c₀=x+v)
    (size : S.F.N≤π.Z) (s : Digit S.F.N z) (u : S.F.L i v)
    (marks : o₀.informed=true → N.sufficient j (r-c₀) (omitGroup π t') (C₀.label t').banned) :
    W.promised o₀ i t' := by
  intro h
  have a : 0<v ∧ 1000*v<S.F.N := S.B.leftShort u
  have := s.1;have := s.2
  exact ⟨j,r-(x+z),r-c₀,rep,N.unshifted j start (by omega) _ _,marks h⟩

theorem promised_shifted
    (rep : o₀.represent N j (r-(x+z)))
    (src : Inlet C₁ N W.reg j g W.step x left c₀ i v e α h a₁)
    (age : -π.Z≤α-(x+z-left) ∧ α-(x+z-left)≤π.Z)
    (size : S.F.N≤π.Z) (s : Digit S.F.N z)
    (marks : o₀.informed=true → N.sufficient j (r-c₀) (omitGroup π t') (C₀.label t').banned) :
    W.promised o₀ i t' := by
  intro yes
  have := s.1;have := s.2;have := src.nominal.1;have := src.nominal.2
  exact ⟨j,r-(x+z),r-c₀,rep,src.inform _ age (by omega) _,marks yes⟩

theorem no_message (C₁ : Harness C₀ π) (B : Type)
    (notice : W.promised o₀ i t')
    (l : S.F.L i v) (u : S.F.R t' y) (ne : i≠t')
    (near : Physical.Near S.F.N G.D v y z) :
    informed C₀ N B z (some o₀)=none := by
  cases h : o₀.informed
  · exact not_stated _ _ _ _ h
  · obtain ⟨j,w,m,v,s,k⟩ := notice h
    exact omitted C₁ o₀ v (reported C₀ ne l u near) s k

theorem ordinary_marks (t : S.tag) (j : Pitch π)
    (start : c₀=x+v) (left : S.F.L t v)
    (scalar : Digit S.F.N z) (size : S.F.N≤π.Z)
    (bank : (C₀.label t).banned=N.colorList j (r-(x+z))) :
    N.sufficient j (r-c₀) (omitGroup π t) (C₀.label t).banned := by
  have a : 0<v ∧ 1000*v<S.F.N := S.B.leftShort left
  have := scalar.1;have := scalar.2
  rw [bank]
  exact CountClock.Machine.Transport.sufficient (N.unshifted j start (by omega) _ _)

end Circuit
end
end GSH.Terminal
