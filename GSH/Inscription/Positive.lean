module

public import GSH.Inscription.Names
public import GSH.Wiring.Shifted

@[expose] public section

/-! Fix the early label at the same time as the color tests,
before any of the prescribed counter placements. -/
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

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}


variable (μ : Inscription.Labels C₀ X) (ξ : X)

theorem preliminaryAt
    (phase : Pattern L j.q g (left+α) α φ o)
    (good : Design N j L x z r m s t₀ name H₀) :
    ∃ j₀ param, S.name j₀=name ∧
      ∀ off, ∀ draft : S.B.Draft z .positive j₀ param off,
      ∀ req : Pinning.Assembly.Request draft, ∀ i t u y,
        req.Issued i t u y → μ.stamp t=ξ ∧ Armed C₀ N j g x z left r m α s t₀ name t := by
  obtain ⟨j₀,l,e₀⟩ := μ.write H₀ ξ
  obtain ⟨b,d,e⟩ := C₀.pack ⟨φ,N.s.plain m,0,0⟩ o
  refine ⟨j₀,b,(C₀.command _).trans ((congrArg Header.call l).trans good.call),?_⟩
  intro _ _ _ _ _ _ _ verify
  obtain ⟨a,g,u,h⟩ := C₀.stored verify
  refine ⟨(μ.tag verify).trans e₀,?_,?_,?_,h⟩
  · rw [a,l];exact good
  · rw [Equipment.plain,g,d]
  · rw [g,d,u,e];exact phase


theorem allocateAt (C₁ : Harness C₀ π) (step : Int) (R₀ : Pilot.Registry S.tag num S.F.N)
    (s t₀ : Screen) (name : Call p M V) (assign : S.tag → Int → Int → Y)
    (b : Field N j L num x z left ℓ r m)
    (fit : 9<c) (p₀ : Mix.Period.Least j.q g)
    (fresh : j.q≤L.Q → ¬N.backup m) (few : Mix.Small Δ 2) :
    S.allocation R₀ L π.B step j.q π.d x z ℓ r left g name
      (fun t u v => μ.stamp t=ξ ∧ Ready C₁ N R₀ j g x z left r m step s t₀ name assign Δ t u v) 4 := by
  obtain ⟨d,k⟩ := choose (D:=D) N j L x z r m s t₀ name fresh
  have avoid := (CountClock.Machine.sparing R₀.book few).image (copy S)
  intro α da use a table
  obtain ⟨_,_,phase⟩ := pattern p₀ use
  obtain ⟨j₀,param,code,copies⟩ := preliminaryAt μ ξ phase k
  refine ⟨j₀,param,0,0,code,⟨Int.le_refl _,G.pos⟩,?_⟩
  intro draft req
  refine ⟨_,avoid,?_⟩
  intro i live t u y key _ ok
  have spared : CountClock.Machine.spared R₀.book Δ t := by
    apply byContradiction
    exact fun v => live ⟨t,v,key.2.1⟩
  have good : Digit S.F.N u := by
    have hl : 10000*S.width<u := ok.large
    have hs : 1000*u<S.F.N := ok.short
    have := S.width_bounds
    exact ⟨by omega,by omega⟩
  obtain ⟨label,a⟩ := copies _ _ _ _ _ _ _ key
  obtain ⟨j,k,p₁,l,r,v⟩ := request C₁ step assign b a fit da good spared table
  exact ⟨j,k,p₁,l,r,fun d x y z => ⟨label,v d x y z⟩⟩

theorem shiftedAt (C₁ : Harness C₀ π) (s t₀ : Screen) (assign : S.tag → Int → Int → Y)
    (b : Field N j L num x z left ℓ r m)
    (fit : 9<c) (fresh : j.q≤L.Q → ¬N.backup m) (few : Mix.Small Δ 2)
    (common : Pilot.Common a₀ π.d K.τ num) (base : Pilot.Basis (B:=S.B) R₀ step π.B)
    (stretch : Orbit.Stretch L f g j.q π.d ℓ r)
    (space : 3*(L.k+j.q)≤δ) (wide : π.d≤Clock.trigger δ)
    (aligned : L.Q<j.q → L.enters j.q g left)
    (pt : PowerTrials.Point S.B z)
    (W : Pinning.Assembly.Protection S.B veto display) (long : S.F.N≤step)
    (room : 4+reserve n L.k<G.copies) :
    Nonempty (clock.Spares J₀.requests f δ π.d 0
      (S.readyFar J₀ veto display f g x z (S.F.lev K.n).L j.q L .positive
        (fun t u v => μ.stamp t=ξ ∧ Ready C₁ N R₀ j g x z left r m step s t₀ J₀.call assign Δ t u v))) :=
  S.shifted common base b.runway stretch space wide aligned pt W long room
    (allocateAt μ ξ C₁ step R₀ s t₀ J₀.call assign b fit stretch.least fresh few)

end
end GSH.Wiring
