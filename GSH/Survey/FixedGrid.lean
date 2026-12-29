module

public import GSH.Survey.LeftEdge

@[expose] public section

/-! A fixed signed argument needs just a bounded displacement
and at most two subsequent reset signals. -/
set_option autoImplicit false
namespace GSH.Survey
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Mix.Tiles Mix.Residues
variable (X : Tiling s) (W : Sweep A M Y d) {o : Tape A M Y d → Int}
    (o₀ : Observable (fun t => o t%X.program.S))
include o₀

theorem future (x : Int) (nx : x≤0) (k : Nat) :
    Observable (fun t => Sample.sample X x (o t) (W.future k t 0)) := by
  have near := (Arc.cap (α:=A) (M:=M) (D:=Y) (d:=d) s.g).two
    (Sample.read_ref X W o₀).right
    (fun y r => if y<x+s.g then some (((y:Int)-x).toNat,r) else none)
  have read := W.reader k ((Sample.offset X).right.two near Prod.mk)
  apply (o₀.two (leftEdge read) (fun a b => b.getD (a,none))).by_equal
  intro t u g
  have same (t : Tape A M Y d) :
      (W.read k (fun t i j => (((j:Int)-X.program.lead)%X.program.S,
        if (min s.g (j-i):Nat)<x+s.g then some (((min s.g (j-i):Nat)-x:Int).toNat,
          Sample.ref X (o t) (W.future 0 t j)%X.program.S) else none)) t 0).getD
        (o t%X.program.S,none) = Sample.sample X x (o t) (W.future k t 0) := by
    unfold Sweep.read
    cases e : W.future k t 0 with
    | nil => rfl
    | cons z l =>
      have h := (W.mem _ (t:=t) (x:=0) (z:=z)).mp (by rw [e];simp)
      simp only [List.head?_cons,Option.map_some,Option.getD_some,Sample.sample,←W.tail _ e,
        show (z.toNat:Int)=z by omega,Nat.sub_zero]
      split <;> split <;> first | omega | rfl | congr 4 <;> omega
  exact (same _).symm.trans (g.trans (same _))

theorem sample (x : Int) (nx : x≤0) :
    Observable (fun t => Sample.sample X x (o t) (trailing X W x t)) := by
  have test := W.regular.absolute 0
  have first := leftEdge (Sample.read_ref X W o₀)
  have later := future X W o₀ x nx (x+X.program.delay).toNat
  apply (test.two (first.two later Prod.mk) Prod.mk).by_equal
  intro t u e
  obtain ⟨p,c⟩ := Prod.mk.inj e
  obtain ⟨f,h⟩ := Prod.mk.inj c
  change ((0:Int)∈W.points t) = ((0:Int)∈W.points u) at p
  rw [trace,trace]
  split
  next w =>
    rw [ite_eq_left ⟨w.1,(Iff.of_eq p).mp w.2⟩]
    simp only [Sample.sample,f]
  next w => rw [ite_eq_right (fun k => w ⟨k.1,(Iff.of_eq p).mpr k.2⟩)];exact h

theorem angle (x : Int) (nx : x≤0)
    (spread : ∀ t a b, a∈W.points t → b∈W.points t → a<b → a+(s.g:Int)≤b) :
    Observable (fun t => X.grid (o t) (W.points t) x) := by
  apply (sample X W o₀ x nx).by_equal
  intro t u e
  rw [display _ _ _ _ _ (spread _),display _ _ _ u _ (spread _),e]

end
end GSH.Survey
