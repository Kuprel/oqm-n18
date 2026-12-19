import N18.Coupled.Chain

/-! # The edges and knot spacing for interval 1 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

def slab1 : Slab where
  c₀ := 200000
  c₁ := 207500
  S₀ := 979803
  S₁ := 978245
  fits := by
    refine ⟨203450/1000000,979085/1000000,?_⟩
    norm_num [side,Edge.Fits,Exact.read,D]

def line1_1 : Line := ⟨6000,116560,⟨0,28000⟩,120931,⟨0,29050⟩,1312⟩

theorem ends1_1 : line1_1.Ends ⟨0,1500⟩ ⟨6000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_1,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_1 : slab1.initial.Joins line1_1.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_1,Slab.initial,slab1,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_2 : Line := ⟨9000,124402,⟨0,24064⟩,128382,⟨0,24789⟩,4667⟩

theorem ends1_2 : line1_2.Ends ⟨0,2250⟩ ⟨9000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_2,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_2 : line1_1.strand.Joins line1_2.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_2,line1_1,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_3 : Line := ⟨20000,138268,⟨0,19977⟩,142432,⟨0,20617⟩,9546⟩

theorem ends1_3 : line1_3.Ends ⟨0,5000⟩ ⟨20000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_3,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_3 : line1_2.strand.Joins line1_3.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_3,line1_2,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_4 : Line := ⟨46000,154747,⟨0,12806⟩,158364,⟨0,14396⟩,15424⟩

theorem ends1_4 : line1_4.Ends ⟨0,11500⟩ ⟨46000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_4,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_4 : line1_3.strand.Joins line1_4.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_4,line1_3,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_5 : Line := ⟨72000,176362,⟨5202,0⟩,179516,⟨3450,0⟩,17262⟩

theorem ends1_5 : line1_5.Ends ⟨0,18000⟩ ⟨72000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_5,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_5 : line1_4.strand.Joins line1_5.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_5,line1_4,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_6 : Line := ⟨105000,203021,⟨22034,0⟩,207424,⟨22260,0⟩,23314⟩

theorem ends1_6 : line1_6.Ends ⟨0,26250⟩ ⟨105000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_6,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_6 : line1_5.strand.Joins line1_6.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_6,line1_5,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_7 : Line := ⟨140000,246349,⟨29008,0⟩,250202,⟨29221,0⟩,18688⟩

theorem ends1_7 : line1_7.Ends ⟨0,35000⟩ ⟨140000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_7,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_7 : line1_6.strand.Joins line1_7.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_7,line1_6,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_8 : Line := ⟨170000,283888,⟨36663,0⟩,286143,⟨37125,0⟩,18898⟩

theorem ends1_8 : line1_8.Ends ⟨0,42500⟩ ⟨170000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_8,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_8 : line1_7.strand.Joins line1_8.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_8,line1_7,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_9 : Line := ⟨200000,325952,⟨42255,0⟩,324016,⟨43341,0⟩,19120⟩

theorem ends1_9 : line1_9.Ends ⟨0,50000⟩ ⟨200000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_9,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_9 : line1_8.strand.Joins line1_9.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_9,line1_8,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_10 : Line := ⟨235000,362090,⟨44845,0⟩,367340,⟨44855,0⟩,19688⟩

theorem ends1_10 : line1_10.Ends ⟨0,58750⟩ ⟨191250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_10,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_10 : line1_9.strand.Joins line1_10.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_10,line1_9,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_11 : Line := ⟨270000,408885,⟨43995,0⟩,412487,⟨44959,0⟩,20918⟩

theorem ends1_11 : line1_11.Ends ⟨0,67500⟩ ⟨182500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_11,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_11 : line1_10.strand.Joins line1_11.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_11,line1_10,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_12 : Line := ⟨305000,440972,⟨42728,0⟩,448132,⟨45251,0⟩,14384⟩

theorem ends1_12 : line1_12.Ends ⟨0,76250⟩ ⟨173750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_12,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_12 : line1_11.strand.Joins line1_12.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_12,line1_11,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_13 : Line := ⟨335000,462707,⟨31915,0⟩,470999,⟨34654,0⟩,14287⟩

theorem ends1_13 : line1_13.Ends ⟨0,83750⟩ ⟨166250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_13,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_13 : line1_12.strand.Joins line1_13.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_13,line1_12,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_14 : Line := ⟨365000,484518,⟨19310,0⟩,491581,⟨23122,0⟩,13280⟩

theorem ends1_14 : line1_14.Ends ⟨0,91250⟩ ⟨158750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_14,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_14 : line1_13.strand.Joins line1_14.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_14,line1_13,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_15 : Line := ⟨395000,507869,⟨2874,0⟩,517676,⟨767,0⟩,17613⟩

theorem ends1_15 : line1_15.Ends ⟨0,98750⟩ ⟨151250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_15,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_15 : line1_14.strand.Joins line1_15.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_15,line1_14,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_16 : Line := ⟨430000,537200,⟨0,15192⟩,547040,⟨0,17730⟩,17052⟩

theorem ends1_16 : line1_16.Ends ⟨0,107500⟩ ⟨142500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_16,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_16 : line1_15.strand.Joins line1_16.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_16,line1_15,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_17 : Line := ⟨465000,564863,⟨0,29678⟩,573808,⟨0,30432⟩,16668⟩

theorem ends1_17 : line1_17.Ends ⟨0,116250⟩ ⟨133750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_17,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_17 : line1_16.strand.Joins line1_17.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_17,line1_16,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_18 : Line := ⟨510000,595907,⟨0,38239⟩,604349,⟨0,38391⟩,22295⟩

theorem ends1_18 : line1_18.Ends ⟨0,127500⟩ ⟨122500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_18,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_18 : line1_17.strand.Joins line1_18.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_18,line1_17,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_19 : Line := ⟨565000,631529,⟨0,44053⟩,639750,⟨0,44266⟩,22952⟩

theorem ends1_19 : line1_19.Ends ⟨0,141250⟩ ⟨108750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_19,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_19 : line1_18.strand.Joins line1_19.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_19,line1_18,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_20 : Line := ⟨630000,670168,⟨0,46582⟩,678025,⟨0,46674⟩,28345⟩

theorem ends1_20 : line1_20.Ends ⟨0,157500⟩ ⟨92500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_20,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_20 : line1_19.strand.Joins line1_20.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_20,line1_19,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_21 : Line := ⟨715000,716566,⟨0,43836⟩,723947,⟨0,43758⟩,34128⟩

theorem ends1_21 : line1_21.Ends ⟨0,178750⟩ ⟨71250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_21,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_21 : line1_20.strand.Joins line1_21.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_21,line1_20,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_22 : Line := ⟨800000,760719,⟨0,35282⟩,767485,⟨0,35044⟩,26515⟩

theorem ends1_22 : line1_22.Ends ⟨0,200000⟩ ⟨50000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_22,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_22 : line1_21.strand.Joins line1_22.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_22,line1_21,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_23 : Line := ⟨845000,804331,⟨0,28376⟩,803601,⟨0,28121⟩,21755⟩

theorem ends1_23 : line1_23.Ends ⟨0,155000⟩ ⟨38750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_23,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_23 : line1_22.strand.Joins line1_23.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_23,line1_22,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_24 : Line := ⟨880000,840170,⟨0,22513⟩,839210,⟨0,22253⟩,18145⟩

theorem ends1_24 : line1_24.Ends ⟨0,120000⟩ ⟨30000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_24,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_24 : line1_23.strand.Joins line1_24.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_24,line1_23,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_25 : Line := ⟨910000,872467,⟨0,17331⟩,871302,⟨0,17088⟩,15407⟩

theorem ends1_25 : line1_25.Ends ⟨0,90000⟩ ⟨22500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_25,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_25 : line1_24.strand.Joins line1_25.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_25,line1_24,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_26 : Line := ⟨935000,901400,⟨0,13460⟩,900058,⟨0,13287⟩,13813⟩

theorem ends1_26 : line1_26.Ends ⟨0,65000⟩ ⟨16250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_26,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_26 : line1_25.strand.Joins line1_26.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_26,line1_25,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_27 : Line := ⟨956000,927631,⟨0,10855⟩,926090,⟨0,10719⟩,11208⟩

theorem ends1_27 : line1_27.Ends ⟨0,44000⟩ ⟨11000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_27,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_27 : line1_26.strand.Joins line1_27.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_27,line1_26,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_28 : Line := ⟨972000,950732,⟨0,8099⟩,947606,⟨0,6297⟩,9166⟩

theorem ends1_28 : line1_28.Ends ⟨0,28000⟩ ⟨7000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_28,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_28 : line1_27.strand.Joins line1_28.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_28,line1_27,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_29 : Line := ⟨984000,966035,⟨0,1454⟩,964298,⟨0,730⟩,7281⟩

theorem ends1_29 : line1_29.Ends ⟨0,16000⟩ ⟨4000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_29,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_29 : line1_28.strand.Joins line1_29.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_29,line1_28,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line1_30 : Line := ⟨992000,979122,⟨1367,0⟩,979632,⟨172,0⟩,4269⟩

theorem ends1_30 : line1_30.Ends ⟨0,8000⟩ ⟨2000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line1_30,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins1_30 : line1_29.strand.Joins line1_30.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line1_30,line1_29,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

end
end N18.Coupled
