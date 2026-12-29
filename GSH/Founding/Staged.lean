module

public import GSH.Founding.Launch

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Fixture Incidence Hot
variable {e : Fixture.Line C a} {k : Fixture.First e} {P : Area k} {length h : Nat}
    {Z : Type} {b c reserve : Nat} {k₁ : Fixture.First e} {r₁ : Fixture.Level k₁}
    {N : r₁.System Z c} {P₁ : Area k₁}

/-- Given a fixed basis for the ports, we can make all the choices up
to the angular alphabet. The terminal level is still free. -/
theorem prepare (K : Service T p)
    (indep : Coprime (2*K.τ) D.order)
    (ha : Listed A) (hm : Listed M) (hv : Listed V)
    (letter : A) (laws : Laws T) :
    ∃ (μ : Products M) (E : Type) (G : Pinning.Config E K.n K.τ)
      (S : Station K G) (L : Orbit.Lamp A) (a : Orbit.Factors L)
      (C : Equipment S D L.Q) (clock : Clock D a) (e : Fixture.Line C a)
      (k : Fixture.First e) (P : Area k) (length : Nat),
      Nonempty (Place μ clock P length) ∧ Nonempty (Inscription.Labels C (Letters U M V)) := by
  obtain ⟨μ⟩ := Fixture.products hm
  obtain ⟨st⟩ := Founding.station K D hv μ indep
  obtain ⟨e,ex,_,long⟩ := st.ok.early 0
  obtain ⟨k,P,length,sizes,_⟩ := st.ok.prepare ex 0
  obtain ⟨code⟩ := Geom.code_exists ha hm
  exact ⟨μ,st.E,st.G,st.S,st.lamp,st.factors,st.ports,st.clock,e,k,P,length,
    ⟨⟨ha,hv,laws,letter,code,st.ok,sizes,long⟩⟩,⟨st.labels⟩⟩

end
end GSH.Founding
