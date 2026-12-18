"""One fixed camera for the five illustrated tangents. GPT-6.3-Astra."""
from dataclasses import dataclass
from math import cos, radians, sin, sqrt
from model import at, dot, foot, labels, norm2, sub

EXAMPLES = ('212', '223', '234', '246', '256')


def scaled(a, s):
    return tuple(s*x for x in a)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def unit(a):
    return scaled(a, 1/sqrt(norm2(a)))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y*w-z*v, z*u-x*w, x*v-y*u)


def segment(key, points):
    first, _, _, last = labels(key)
    return (points[first][0]-2.75, points[last][0]+2.25)


@dataclass
class Camera:
    azimuth: float = 62.2
    yaw: float = -23
    roll: float = -3
    distance: float = 49
    target: tuple = (16.5, .95, .3)

    def __post_init__(self):
        a, b, z = map(radians, (self.azimuth, self.yaw, self.roll))
        front = (-sin(b), cos(b)*cos(a), cos(b)*sin(a))
        up = (0, sin(a), -cos(a))
        right = (cos(b), sin(b)*cos(a), sin(b)*sin(a))
        self.basis = (sub(scaled(right, cos(z)), scaled(up, sin(z))),
                      add(scaled(right, sin(z)), scaled(up, cos(z))),
                      scaled(front, -1))
        self.eye = add(self.target, scaled(front, self.distance))

    def rotate(self, v):
        return tuple(dot(v, a) for a in self.basis)

    def convert(self, point):
        return self.rotate(sub(point, self.eye))

    def project(self, p):
        x, y, z = self.convert(p)
        return self.distance*x/z, self.distance*y/z

    def bounds(self, point):
        # Extremal ray slopes for a unit ball in the xz and yz sections.
        x, y, z = self.convert(point)
        return tuple(self.distance*(a*z+sign*sqrt(z*z+a*a-1))/(z*z-1)
                     for sign in (-1, 1) for a in (x, y))

    def prepare(self, points, groups):
        self.boxes = {k: self.bounds(p) for k, p in points.items()}
        for k, following in zip(self.boxes, list(self.boxes)[1:]):
            if self.boxes[k][2] >= self.boxes[following][0]:
                raise ValueError(f'overlapping outlines of {k} and {following}')
        self.segments = {}
        for key in EXAMPLES:
            mid = groups[key][0].mid
            self.segments[key] = [at(mid, x) for x in segment(key, points)]
            self.check_view(key, mid, points)
        xs, ys = zip(*(self.project(t) for ends in self.segments.values() for t in ends))
        self.left = min(*xs, *(v[0] for v in self.boxes.values())) - .70
        self.right = max(*xs, *(v[2] for v in self.boxes.values())) + .70
        self.bottom = min(min(ys)-.45, *(v[1]-.92 for v in self.boxes.values()))
        self.top = max(max(ys)+.35, *(v[3]+1.25 for v in self.boxes.values()))
        self.width = self.right-self.left
        self.height = self.top-self.bottom

    def check_view(self, key, mid, points):
        # This numerical check concerns only the illustration. The exact
        # certificate for the spatial line is independent of the camera.
        o = at(mid, 0)
        normal = unit(cross((1, mid[1], mid[3]), sub(self.eye, o)))
        for k, p in points.items():
            if k in labels(key):
                q = foot(mid, p)
                if dot(sub(self.eye, q), sub(q, p)) <= 0:
                    raise ValueError(f'{key}: contact on back of {k}')
            # The plane through the eye and line must miss every other ball.
            elif abs(dot(normal, sub(p, o))) <= 1:
                raise ValueError(f'{key}: crosses the silhouette of {k}')
