module

public import GSH.Wiring.Pattern

@[expose] public section

/-!
All preliminary color choices are made before any numerical
split. The occupied groups of the low report, the informed
reports and comparison gate are independent.
-/
set_option autoImplicit false
namespace GSH.Wiring
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock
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

structure Design (N : CountClock.Machine π I Y c) (j : Pitch π) (L : Orbit.Lamp A)
    (x z r m : Int) (s t₀ : Screen) (name : Call p M V)
    (b : Header D M V) : Prop where
  call : b.call=name
  banned : b.banned=N.colorList j (r-(x+z))
  guard : N.fit m (decide (j.q≤L.Q)) b.exposure.1
  shade : π.usable m b.exposure.2
  unoccupied : N.occupied m≠some b.informed.1
  east : s.permits b.informed.1 b.informed.2
  west : t₀.permits b.informed.1 b.informed.2

theorem choose (N : CountClock.Machine π I Y c) (j : Pitch π) (L : Orbit.Lamp A)
    (x z r m : Int) (s t₀ : Screen) (name : Call p M V)
    (fresh : j.q≤L.Q → ¬N.backup m) :
    ∃ b : Header D M V, Design N j L x z r m s t₀ name b := by
  obtain ⟨g,u⟩ := CountClock.Machine.fit_choice (b₀:=decide (j.q≤L.Q))
    (fun h => fresh (of_decide_eq_true h))
  obtain ⟨t,w⟩ := π.shade m
  obtain ⟨k,i,n,u₁,u₂⟩ := s.choice t₀ (N.occupied m)
  exact ⟨⟨name,(g,t),(k,i),N.colorList j (r-(x+z)),⟨0,by unfold spares;omega⟩⟩,
    rfl,rfl,u,w,n,u₁,u₂⟩

structure Armed (C₀ : Equipment S D L.Q) (N : CountClock.Machine π I Y c)
    (j : Pitch π) (g : High.Line A) (x z left r m α : Int)
    (s t₀ : Screen) (name : Call p M V) (t : S.tag) : Prop where
  registered : Design N j L x z r m s t₀ name (C₀.label t)
  plain : C₀.plain t=N.s.plain m
  phase : Pattern L j.q g (left+α) α (C₀.params t).lamp (C₀.offset t)
  main : S.B.typeOf t.1=.positive

theorem preliminary (C₀ : Equipment S D L.Q)
    (phase : Pattern L j.q g (left+α) α φ o)
    (good : Design N j L x z r m s t₀ name H₀) :
    ∃ j₀ param, S.name j₀=name ∧
      ∀ off, ∀ draft : S.B.Draft z .positive j₀ param off,
      ∀ req : Pinning.Assembly.Request draft, ∀ i t u y,
        req.Issued i t u y → Armed C₀ N j g x z left r m α s t₀ name t := by
  obtain ⟨j₀,l⟩ := C₀.write H₀
  obtain ⟨b,d,e⟩ := C₀.pack ⟨φ,N.s.plain m,0,0⟩ o
  refine ⟨j₀,b,(C₀.command _).trans ((congrArg Header.call l).trans good.call),?_⟩
  intro _ _ _ _ _ _ _ verify
  obtain ⟨a,g,u,h⟩ := C₀.stored verify
  refine ⟨?_,?_,?_,h⟩
  · rw [a,l];exact good
  · rw [Equipment.plain,g,d]
  · rw [g,d,u,e];exact phase

end
end GSH.Wiring
