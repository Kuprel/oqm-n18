import N18.Coupled.Chain

/-! # The edges and knot spacing for interval 2 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

def slab2 : Slab where
  c₀ := 207500
  c₁ := 216000
  S₀ := 978245
  S₁ := 976406
  fits := by
    refine ⟨211450/1000000,977388/1000000,?_⟩
    norm_num [side,Edge.Fits,Exact.read,D]

def line2_1 : Line := ⟨6000,120931,⟨0,29050⟩,125885,⟨0,30240⟩,1770⟩

theorem ends2_1 : line2_1.Ends ⟨0,1500⟩ ⟨6000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_1,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_1 : slab2.initial.Joins line2_1.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_1,Slab.initial,slab2,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_2 : Line := ⟨10000,129764,⟨0,24370⟩,134087,⟨0,25273⟩,5613⟩

theorem ends2_2 : line2_2.Ends ⟨0,2500⟩ ⟨10000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_2,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_2 : line2_1.strand.Joins line2_2.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_2,line2_1,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_3 : Line := ⟨21000,143247,⟨0,20384⟩,147539,⟨0,21303⟩,8686⟩

theorem ends2_3 : line2_3.Ends ⟨0,5250⟩ ⟨21000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_3,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_3 : line2_2.strand.Joins line2_3.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_3,line2_2,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_4 : Line := ⟨46000,158364,⟨0,14396⟩,162438,⟨0,16177⟩,14553⟩

theorem ends2_4 : line2_4.Ends ⟨0,11500⟩ ⟨46000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_4,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_4 : line2_3.strand.Joins line2_4.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_4,line2_3,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_5 : Line := ⟨72000,179516,⟨3450,0⟩,183075,⟨1420,0⟩,17630⟩

theorem ends2_5 : line2_5.Ends ⟨0,18000⟩ ⟨72000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_5,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_5 : line2_4.strand.Joins line2_5.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_5,line2_4,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_6 : Line := ⟨105000,207424,⟨22260,0⟩,212357,⟨22519,0⟩,23375⟩

theorem ends2_6 : line2_6.Ends ⟨0,26250⟩ ⟨105000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_6,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_6 : line2_5.strand.Joins line2_6.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_6,line2_5,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_7 : Line := ⟨140000,250202,⟨29221,0⟩,252914,⟨29729,0⟩,18735⟩

theorem ends2_7 : line2_7.Ends ⟨0,35000⟩ ⟨140000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_7,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_7 : line2_6.strand.Joins line2_7.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_7,line2_6,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_8 : Line := ⟨170000,286143,⟨37125,0⟩,288693,⟨37673,0⟩,20313⟩

theorem ends2_8 : line2_8.Ends ⟨0,42500⟩ ⟨170000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_8,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_8 : line2_7.strand.Joins line2_8.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_8,line2_7,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_9 : Line := ⟨200000,324016,⟨43341,0⟩,320816,⟨44733,0⟩,16446⟩

theorem ends2_9 : line2_9.Ends ⟨0,50000⟩ ⟨200000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_9,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_9 : line2_8.strand.Joins line2_9.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_9,line2_8,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_10 : Line := ⟨230000,359830,⟨45075,0⟩,366286,⟨44889,0⟩,20617⟩

theorem ends2_10 : line2_10.Ends ⟨0,57500⟩ ⟨192500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_10,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_10 : line2_9.strand.Joins line2_10.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_10,line2_9,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_11 : Line := ⟨265000,405689,⟨45700,0⟩,408377,⟨47649,0⟩,19664⟩

theorem ends2_11 : line2_11.Ends ⟨0,66250⟩ ⟨183750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_11,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_11 : line2_10.strand.Joins line2_11.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_11,line2_10,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_12 : Line := ⟨300000,441991,⟨46396,0⟩,445632,⟨48207,0⟩,16469⟩

theorem ends2_12 : line2_12.Ends ⟨0,75000⟩ ⟨175000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_12,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_12 : line2_11.strand.Joins line2_12.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_12,line2_11,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_13 : Line := ⟨335000,470999,⟨34654,0⟩,476867,⟨45540,0⟩,17672⟩

theorem ends2_13 : line2_13.Ends ⟨0,83750⟩ ⟨166250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_13,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_13 : line2_12.strand.Joins line2_13.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_13,line2_12,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_14 : Line := ⟨375000,499624,⟨16779,0⟩,506352,⟨24125,0⟩,19678⟩

theorem ends2_14 : line2_14.Ends ⟨0,93750⟩ ⟨156250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_14,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_14 : line2_13.strand.Joins line2_14.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_14,line2_13,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_15 : Line := ⟨410000,530295,⟨0,7137⟩,541960,⟨0,10187⟩,20255⟩

theorem ends2_15 : line2_15.Ends ⟨0,102500⟩ ⟨147500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_15,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_15 : line2_14.strand.Joins line2_15.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_15,line2_14,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_16 : Line := ⟨450000,562670,⟨0,25737⟩,572065,⟨0,24109⟩,18378⟩

theorem ends2_16 : line2_16.Ends ⟨0,112500⟩ ⟨137500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_16,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_16 : line2_15.strand.Joins line2_16.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_16,line2_15,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_17 : Line := ⟨495000,594335,⟨0,36063⟩,604370,⟨0,36439⟩,21858⟩

theorem ends2_17 : line2_17.Ends ⟨0,123750⟩ ⟨126250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_17,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_17 : line2_16.strand.Joins line2_17.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_17,line2_16,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_18 : Line := ⟨550000,630348,⟨0,43027⟩,640021,⟨0,43282⟩,23782⟩

theorem ends2_18 : line2_18.Ends ⟨0,137500⟩ ⟨112500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_18,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_18 : line2_17.strand.Joins line2_18.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_18,line2_17,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_19 : Line := ⟨620000,672353,⟨0,46577⟩,681568,⟨0,46710⟩,31488⟩

theorem ends2_19 : line2_19.Ends ⟨0,155000⟩ ⟨95000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_19,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_19 : line2_18.strand.Joins line2_19.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_19,line2_18,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_20 : Line := ⟨710000,721330,⟨0,44087⟩,729956,⟨0,44008⟩,35368⟩

theorem ends2_20 : line2_20.Ends ⟨0,177500⟩ ⟨72500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_20,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_20 : line2_19.strand.Joins line2_20.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_20,line2_19,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_21 : Line := ⟨800000,767485,⟨0,35044⟩,775369,⟨0,34763⟩,28284⟩

theorem ends2_21 : line2_21.Ends ⟨0,200000⟩ ⟨50000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_21,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_21 : line2_20.strand.Joins line2_21.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_21,line2_20,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_22 : Line := ⟨855000,813603,⟨0,26483⟩,812608,⟨0,26179⟩,26918⟩

theorem ends2_22 : line2_22.Ends ⟨0,145000⟩ ⟨36250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_22,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_22 : line2_21.strand.Joins line2_22.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_22,line2_21,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_23 : Line := ⟨900000,860406,⟨0,18795⟩,859086,⟨0,18499⟩,23053⟩

theorem ends2_23 : line2_23.Ends ⟨0,100000⟩ ⟨25000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_23,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_23 : line2_22.strand.Joins line2_23.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_23,line2_22,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_24 : Line := ⟨935000,900058,⟨0,13287⟩,898452,⟨0,13081⟩,18255⟩

theorem ends2_24 : line2_24.Ends ⟨0,65000⟩ ⟨16250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_24,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_24 : line2_23.strand.Joins line2_24.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_24,line2_23,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_25 : Line := ⟨962000,934716,⟨0,10031⟩,933570,⟨0,9745⟩,14309⟩

theorem ends2_25 : line2_25.Ends ⟨0,38000⟩ ⟨9500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_25,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_25 : line2_24.strand.Joins line2_25.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_25,line2_24,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_26 : Line := ⟨980000,958080,⟨0,1492⟩,959853,⟨0,1505⟩,10902⟩

theorem ends2_26 : line2_26.Ends ⟨0,20000⟩ ⟨5000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_26,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_26 : line2_25.strand.Joins line2_26.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_26,line2_25,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line2_27 : Line := ⟨992000,979632,⟨172,0⟩,979485,⟨72,0⟩,5795⟩

theorem ends2_27 : line2_27.Ends ⟨0,8000⟩ ⟨2000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line2_27,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins2_27 : line2_26.strand.Joins line2_27.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line2_27,line2_26,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

end
end N18.Coupled
