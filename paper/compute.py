"""Compare truncated simplex volume with the slab expression at unit scales."""

from fractions import Fraction

from ouropen_emit import Emitter


def main():
    out = Emitter()
    r = Fraction(3, 2)
    volume = (r**3 - (r - 1)**3) / 6
    out.check('unit_slab', volume == Fraction(1, 2) + Fraction(1, 24))
    out.emit('slabnumerator', volume.numerator, note='Reduced numerator')
    out.emit('slabdenominator', volume.denominator, note='Reduced denominator')
    out.save()


if __name__ == '__main__':
    main()
