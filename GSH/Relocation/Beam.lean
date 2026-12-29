module

public import GSH.Relocation.View

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open GSH.Mix.Microscopic
variable {γ : Orbit.Lamp A} {x y : Int}
namespace Beam

theorem letter (h : Late F t u n m) (pos : (n:Int)≤x) :
    High.line R.letter (letters t) x=High.line R.letter (letters u) (x+((m:Int)-n)) := by
  obtain ⟨l,r,w,rfl,rfl,rfl,rfl,_⟩ := h
  unfold High.line headAt at *
  rw [letters_append,letters_append,List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  rw [show x.toNat-(letters l).length =
    (x+((letters r).length-(letters l).length:Int)).toNat-(letters r).length by omega]

theorem signal (h : Late F t u n m) (pos : (n:Int)≤x) (mark : Compass.ray γ R.letter t x) :
    Compass.ray γ R.letter u (x+((m:Int)-n)) := by
  let d := (m:Int)-n
  rw [show x+((m:Int)-n)=d+x by omega,Compass.ray,←γ.east]
  apply γ.future _ _ _ _ mark
  intro i lo _
  unfold GSH.High.shift
  rw [Int.add_comm d]
  exact (letter h (by omega)).symm

theorem next (h : Late F t u n m) (pos : (n:Int)≤x)
    (mark : Next (Compass.ray γ R.letter t) x y) :
    Next (Compass.ray γ R.letter u) (x+((m:Int)-n)) (y+((m:Int)-n)) := by
  have := mark.2.1
  refine ⟨signal h (by omega) mark.1,by omega,?_⟩
  intro i e lo
  have f := signal h.symm (by omega) e
  have := mark.2.2 _ f (by omega)
  omega

theorem send (h : Late F v u n m) (clip : SamePast t v k)
    (eq : j+m=j'+n)
    (light : ∃ z, Next (Compass.ray γ R.letter t) j z ∧ z+γ.k≤k)
    (pos : (m:Int)≤x) (lo : x≤(j':Int))
    (mark : Next (Compass.ray γ R.letter u) x y) :
    Next (Compass.ray γ R.letter t) (x+((n:Int)-m)) (y+((n:Int)-m)) := by
  obtain ⟨z,hit,early⟩ := light
  have inV := Compass.send γ R.letter clip hit (Int.natCast_nonneg _) early
  have nx := next h.symm pos mark
  have bound := nx.2.2 z inV.1 (by have := inV.2.1;omega)
  exact Compass.send γ R.letter clip.symm nx (by omega) (by omega)

end Beam

end
end GSH.Relocation
