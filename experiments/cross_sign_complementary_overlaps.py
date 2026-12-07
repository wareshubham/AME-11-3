"""Replay edge diagonals from the opposite side of the same cut."""
from fractions import Fraction
from cross_sign_retained_word_check import overlap_table
from four_copy_pair_moments import swap_probability


def complementary_entry(table, h, a, b):
    i,j,t = a.bit_count(),b.bit_count(),(a & b).bit_count()
    return table[(11-h-i-j+t,j-t,i-t,h+t),h]


def main():
    five = overlap_table(5)
    six = overlap_table()
    mismatches = []
    for h in range(6):
        words = [m for m in range(64) if (m.bit_count()-h)%2 == 0]
        for a in words:
            i = a.bit_count()
            diagonal = six[(11-i-h,0,0,i+h),i]
            assert diagonal == complementary_entry(five,h,a,a)
            total = sum(complementary_entry(five,h,a,b) for b in words)
            residual = total-swap_probability(i+h)/3**10
            if residual:
                mismatches.append((h,a,residual))
    outside_one = [complementary_entry(five,1,1,b) for b in range(64) if b.bit_count()==5]
    print("Degree mismatches:",len(mismatches))
    if mismatches:
        print("First mismatch:",mismatches[0])
    required = sum(outside_one,Fraction())/len(outside_one)
    assert not mismatches and required > 0
    print("Required (1,5) edge diagonal (approx.):",float(required))
    print("Exact numerator / denominator:",required)


if __name__ == "__main__":
    main()
