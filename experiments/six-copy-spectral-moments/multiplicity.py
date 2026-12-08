"""Rational cubic and fifth-moment bounds from integer spectral multiplicities."""
from fractions import Fraction as Q


def lower(mean, second, dimension):
    u=(mean+second)/(1+mean)
    mass=(u-mean)/(1+u)
    assert -1<u<=1 and 0<=mass<=1
    expected=dimension*mass
    distance=abs(expected-round(expected))
    cubic_gap=Q(4,15)*(1+u)**3*distance/dimension
    fifth_gap=(2*u*u-u+Q(3,4))*cubic_gap
    return dict(node=u,mass=mass,distance=distance,
                cubic=(1-mass)*u**3-mass+cubic_gap,
                fifth=(1-mass)*u**5-mass+fifth_gap,
                cubic_gain=cubic_gap,fifth_gain=fifth_gap)


def endpoints(cut):
    a,b,c=cut
    mu,second=Q(1,3**a),Q(3)**(2*b-11)
    return lower(mu,second,3**(a+b)),lower(-mu,second,3**(a+b))
