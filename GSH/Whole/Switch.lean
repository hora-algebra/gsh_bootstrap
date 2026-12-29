module

public import GSH.Mixed.Walk
public import GSH.Whole.Choices

@[expose] public section

set_option autoImplicit false
namespace GSH.Whole
open GSH.Avoider GSH.Pay GSH.Mixed GSH.Mixed.Trial
open scoped Classical
noncomputable section

variable {A V I K S N M : Type} {g : RawScale} {R : Raw A g}
    {w u z : Word A} {a : Region}
    {T : Action A M V} {E : Engine N K S M V}
    {root : Word A → Cursor K S}

open Geom Geom.Tape Mixed.Cold
variable {D X Fields : Type} {d : Nat}
    {Q : Inquiry (Symbol A M D d) Fields V} {read : Q.Reader}
    {door : Interface read X}
    {z₁ z₂ : read.Display}
    {w₁ w₂ : Wire A M D X d}
    {l r : Geom.Tape A M D d}

theorem wired (wire₀ : Through w₁) (wire₁ : Through w₂)
    (same : (l++Wire.bare w₁).getLast?=(r++Wire.bare w₂).getLast?)
    (outside : Wire.external w₁=Wire.external w₂)
    (value : (read.pass T z₁ (Wire.bare w₁)).2=(read.pass T z₂ (Wire.bare w₂)).2) :
    door.walk T z₁ w₁=door.walk T z₂ w₂ := by
  obtain ⟨t,a,b,⟨v,h⟩,rfl,ok,hard⟩ := wire₀
  obtain ⟨u,a',b',⟨v',h'⟩,rfl,ok',hard'⟩ := wire₁
  rw [door.sealed T _ ok hard,door.sealed T _ ok' hard']
  have eq : (some (Symbol.output a b v) : Option (Symbol A M D d))=
      some (Symbol.output a' b' v') := by
    rw [Wire.bare_append,Wire.bare_append,←List.append_assoc,←List.append_assoc] at same
    simpa only [show ∀ i k x, Wire.bare ([.output i k x] : Wire A M D X d)=
        [.output i k x.1] from fun _ _ _ => rfl,List.getLast?_concat] using same
  cases eq
  have n : Wire.external t=[] := List.length_eq_zero_iff.mp ((Wire.external_count t).trans ok)
  have m : Wire.external u=[] := List.length_eq_zero_iff.mp ((Wire.external_count u).trans ok')
  rw [Wire.external_append,Wire.external_append,n,m] at outside
  have lift : h=h' := by
    simpa [Wire.external,assignment,hard] using outside
  subst h'
  exact Prod.ext rfl value

end
end GSH.Whole
