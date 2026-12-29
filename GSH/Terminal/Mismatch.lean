module

public import GSH.Terminal.Informed

@[expose] public section

/-!
On an actual angular inequality the combined frame provides
both reports. The exclusion is proved without needing to
tell whether the inequality happened first on the coarse or
on the fine channel.
-/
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
    {veto display : Int → Prop} {Δ : Int → Prop}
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
variable {y₀ a p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

def exclude (C : Equipment S D Q) (l r : S.tag) : Screen :=
  ⟨some (C.label l).informed.1,some (C.label r).informed.1,(C.label r).banned⟩

theorem reported (C : Equipment S D Q) (d : t≠t') (l : S.F.L t u) (r : S.F.R t' y)
    (e : Physical.Near S.F.N S.F.D u y z) :
    cover C z=exclude C t t' := by rw [cover,S.F.cross d l r e];rfl

theorem same (C : Equipment S D Q) (l : S.F.L t u) (l' : S.F.L t v)
    (r : S.F.R t y) : cover C (u+y)=cover C (v+y) := by
  unfold cover
  rw [(S.F.agree l r).2.2.1,(S.F.agree l' r).2.2.1]

theorem omitted (C₁ : Harness C₀ π)
    (C : Survey A) (rep : C.represent N j w)
    (e : cover C₀ z=exclude C₀ t t')
    (send : N.transport j w y₀ (omitGroup π t))
    (receive : N.sufficient j y₀ (omitGroup π t') (C₀.label t').banned) :
    informed C₀ N B z (some C)=none := by
  cases h : C.informed
  · exact not_stated _ _ _ _ h
  rw [stated _ _ _ rep h,indication,
    CountClock.Machine.coarse (s:=cover C₀ z) (m:=y₀) ?_ ?_]
  · rfl
  · intro k ne
    apply send
    rw [e] at ne
    rw [omitGroup,C₁.informed];split
    · simp
    · exact ne
  · rw [e]
    intro k i ne
    apply receive
    rw [omitGroup,C₁.informed];split
    · simp
    · exact ne

theorem vacant (C : Equipment S D Q) (rep : o₀.represent N j w)
    (no : N.action j w (cover C z) .absent (fun _ => True)=none) :
    informed C N B z (some o₀)=none := by
  cases h : o₀.informed
  · exact not_stated _ _ _ _ h
  rw [stated _ _ _ rep h,indication,no];rfl

theorem desired (C : Equipment S D Q) (rep : o₀.represent N j w) (yes : o₀.informed=true)
    (forced : N.action j w (cover C z) .absent (fun _ => True)=some t) :
    informed C N B z (some o₀)=some (direct S t (S.east t) none) := by
  rw [stated _ _ _ rep yes,indication,forced];rfl

end
end GSH.Terminal
